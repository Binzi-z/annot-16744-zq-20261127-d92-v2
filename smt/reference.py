"""小深度完全树的朴素参考实现（差分测试用真值）。

直接用数组保存全部 ``2**depth`` 个叶槽，每槽存 ``(key, value)`` 或 ``None``
（``None``=缺失；值为 ``b""`` 的元组=登记空值）。每次更新都从全部叶槽
自底向上重算整棵树，仅适用于小深度（测试里 depth<=8），作为
:mod:`smt.store` 稀疏实现的对照真值：根、逐槽状态必须完全一致。
"""

from __future__ import annotations

from .hashutil import empty_hashes, hash_internal, hash_leaf, key_path
from .store import MISSING, PRESENT


class ReferenceSMT:
    def __init__(self, depth: int):
        if depth > 12:
            raise ValueError("参考实现仅支持 depth<=12 的小完全树")
        self.depth = depth
        self.slot_count = 1 << depth
        # None 表示未登记；否则是 (key, value)，value 允许为 b""。
        self.slots: list[tuple[bytes, bytes] | None] = [None] * self.slot_count
        self._empty = empty_hashes(depth)

    def _slot_index(self, key: bytes) -> int:
        # 与证明坐标同一约定：取路径摘要的最高 depth 位（MSB-first）。
        path = key_path(key, self.depth)
        return int.from_bytes(path, "big") >> (len(path) * 8 - self.depth)

    def get(self, key: bytes) -> tuple[str, bytes | None]:
        slot = self.slots[self._slot_index(key)]
        if slot is None:
            return MISSING, None
        return PRESENT, slot[1]

    def put(self, key: bytes, value: bytes) -> bytes:
        self.slots[self._slot_index(key)] = (bytes(key), bytes(value))
        return self.root()

    def delete(self, key: bytes) -> bytes:
        idx = self._slot_index(key)
        if self.slots[idx] is None:
            raise KeyError(f"键未登记: {key.hex()}")
        self.slots[idx] = None
        return self.root()

    def root(self) -> bytes:
        layer: list[bytes] = []
        for slot in self.slots:
            layer.append(self._empty[0] if slot is None else hash_leaf(slot[0], slot[1]))
        height = 0
        while len(layer) > 1:
            nxt: list[bytes] = []
            for i in range(0, len(layer), 2):
                if layer[i] == self._empty[height] and layer[i + 1] == self._empty[height]:
                    nxt.append(self._empty[height + 1])
                else:
                    nxt.append(hash_internal(layer[i], layer[i + 1]))
            layer = nxt
            height += 1
        return layer[0]
