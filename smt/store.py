"""内容寻址的持久化节点存储与 O(D) 单键读写。

存储模型
========

* 每条已实体化的节点以其 32 字节承诺哈希为键，不可变；
  叶子记录 ``('L', key, value)``，内部记录 ``('N', left, right)``。
* 空子树不入库——它们的承诺由 :mod:`smt.hashutil` 确定性推出。
* 单键更新沿路径自底向上**写时复制**：只新建 D+1 个节点（实际更少，
  因为空孩子不实体化、双空子树会塌缩回隐式空承诺），绝不遍历全树。
  旧版本根引用的旧节点全部保留，因此多代快照天然共享未改动的子树。

状态区分
========

``get`` 返回 :data:`MISSING`（槽位是 ``empty_hash(0)``）或
:data:`PRESENT`（登记叶子，值允许为 ``b""``）。空值叶子是真叶子，
与缺失完全不同。
"""

from __future__ import annotations

from dataclasses import dataclass

from .hashutil import (
    DEFAULT_DEPTH,
    HASH_SIZE,
    bit_at,
    empty_hashes,
    hash_internal,
    hash_leaf,
    key_path,
)

# get() 的状态标签。
MISSING = "missing"
PRESENT = "present"

# 记录类型标签（叶子承诺与内部承诺已由域标签隔离，这里再做一层存储区分）。
_REC_LEAF = "L"
_REC_NODE = "N"

# 删除操作的哨兵（区别于"写入空值"）。
_DELETE = object()


class PathCollisionError(Exception):
    """两个不同键映射到同一叶槽（小深度下可能发生；256 位深度下忽略不计）。"""


@dataclass(frozen=True)
class LeafRecord:
    key: bytes
    value: bytes


@dataclass(frozen=True)
class NodeRecord:
    left: bytes
    right: bytes


class NodeStore:
    """固定深度 SMT 的内容寻址存储（本身不感知版本，版本由 :class:`~smt.ledger.Ledger` 管）。"""

    def __init__(self, depth: int = DEFAULT_DEPTH):
        if depth <= 0:
            raise ValueError("深度必须为正")
        self.depth = depth
        self._empty = empty_hashes(depth)
        self._records: dict[bytes, LeafRecord | NodeRecord] = {}
        # 观测计数器：最近一次更新实际访问（读取）的已存储节点数。
        self.last_update_accesses = 0
        self.last_update_created = 0

    # ------------------------------------------------------------------ 基础

    @property
    def empty_root(self) -> bytes:
        return self._empty[self.depth]

    @property
    def record_count(self) -> int:
        """当前存储中实体化节点总数（多代共享，不去重版本）。"""
        return len(self._records)

    def empty_hash(self, height: int) -> bytes:
        return self._empty[height]

    def is_empty(self, node_hash: bytes, height: int) -> bool:
        """该承诺在给定高度上是否就是隐式空子树。"""
        return node_hash == self._empty[height]

    def record(self, node_hash: bytes) -> LeafRecord | NodeRecord:
        return self._records[node_hash]

    def is_leaf_hash(self, node_hash: bytes) -> bool:
        rec = self._records.get(node_hash)
        return isinstance(rec, LeafRecord)

    # ------------------------------------------------------------------ 读取

    def get(self, root: bytes, key: bytes) -> tuple[str, bytes | None]:
        """沿单条路径读取，返回 ``(MISSING, None)`` 或 ``(PRESENT, value)``。"""
        path = key_path(key, self.depth)
        node = root
        for level in range(self.depth):
            height = self.depth - level
            if node == self._empty[height]:
                return MISSING, None
            rec = self._records[node]
            if not isinstance(rec, NodeRecord):
                # 叶子提前出现在内部层：结构损坏，按缺失处理不如直接报错。
                raise MalformedTreeError("叶子记录出现在内部层")
            node = rec.right if bit_at(path, level) else rec.left
        if node == self._empty[0]:
            return MISSING, None
        rec = self._records[node]
        if not isinstance(rec, LeafRecord) or rec.key != key:
            # 同槽位被另一个键占据（路径碰撞），对本键而言等同缺失但需显式报错。
            raise PathCollisionError(f"键 {key.hex()} 的叶槽被其他键占用")
        return PRESENT, rec.value

    # ------------------------------------------------------------------ 写入

    def put(self, root: bytes, key: bytes, value: bytes) -> bytes:
        """登记/覆盖 ``key -> value``（``value`` 允许为空 bytes），返回新根。"""
        return self._mutate(root, key, value)

    def delete(self, root: bytes, key: bytes) -> bytes:
        """撤回 ``key``，槽位恢复为隐式空承诺，返回新根。键缺失时抛 :class:`KeyError`。"""
        status, _ = self.get(root, key)
        if status == MISSING:
            raise KeyError(f"键未登记，无法撤回: {key.hex()}")
        return self._mutate(root, key, _DELETE)

    def _mutate(self, root: bytes, key: bytes, value: object) -> bytes:
        if not isinstance(key, (bytes, bytearray)) or len(key) == 0:
            raise ValueError("键必须是非空 bytes")
        path = key_path(bytes(key), self.depth)
        self.last_update_accesses = 0
        self.last_update_created = 0

        def rec(node_hash: bytes, level: int) -> bytes:
            height = self.depth - level  # 当前节点子树高度：depth..0
            if level == self.depth:
                # 叶槽层
                if value is _DELETE:
                    if node_hash == self._empty[0]:
                        raise KeyError(f"键未登记，无法撤回: {bytes(key).hex()}")
                    old = self._records[node_hash]
                    self.last_update_accesses += 1
                    if not isinstance(old, LeafRecord) or old.key != bytes(key):
                        raise PathCollisionError("叶槽被其他键占用")
                    return self._empty[0]
                leaf_h = hash_leaf(bytes(key), bytes(value))  # type: ignore[arg-type]
                if node_hash != leaf_h:
                    if node_hash != self._empty[0]:
                        old = self._records[node_hash]
                        self.last_update_accesses += 1
                        if isinstance(old, LeafRecord) and old.key != bytes(key):
                            raise PathCollisionError(f"路径碰撞: {bytes(key).hex()}")
                    self._records[leaf_h] = LeafRecord(bytes(key), bytes(value))  # type: ignore[arg-type]
                    self.last_update_created += 1
                return leaf_h

            # 内部层：空子树不入库，沿路径把"空承诺"直接传到下一层，
            # 绝不在此处查 _records（否则等于遍历/误读隐式空节点）。
            if node_hash == self._empty[height]:
                left = right = self._empty[height - 1]
            else:
                rec_node = self._records[node_hash]
                self.last_update_accesses += 1
                if not isinstance(rec_node, NodeRecord):
                    raise MalformedTreeError("内部层遇到叶子记录")
                left, right = rec_node.left, rec_node.right

            if bit_at(path, level):
                child = rec(right, level + 1)
                new_left, new_right = left, child
            else:
                child = rec(left, level + 1)
                new_left, new_right = child, right

            if new_left == self._empty[height - 1] and new_right == self._empty[height - 1]:
                # 两个孩子都空：塌缩回隐式空子树，不产生内部节点。
                return self._empty[height]
            new_hash = hash_internal(new_left, new_right)
            if new_hash not in self._records:
                self._records[new_hash] = NodeRecord(new_left, new_right)
                self.last_update_created += 1
            return new_hash

        return rec(root, 0)


class MalformedTreeError(Exception):
    """存储结构与固定深度形状不一致。"""
