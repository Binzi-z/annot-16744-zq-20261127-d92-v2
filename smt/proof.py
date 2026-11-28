"""批量剪枝 Merkle 证明：生成、唯一编码、独立验证器。

证明里有什么
=============

证明只携带"必要的共享旁支"——把每个查询沿路径重算到根所需的最少节点集合，
共前缀的旁支在多个查询间只出现一次。条目按树坐标 ``(level, index)`` 寻址：

* :data:`KIND_EMPTY`：该坐标是高度 ``depth-level`` 的隐式空子树，
  无载荷，验证器用确定性空表自行推出承诺；
* :data:`KIND_LEAF`：该坐标（只允许叶槽层 ``level=depth``）是登记叶子，
  载荷为完整键与值，验证器重算 ``H_leaf(key,value)``，并核对键的路径
  与条目坐标一致（叶键绑定）；
* :data:`KIND_NODE`：该坐标是内部节点，载荷为左/右孩子的 32 字节承诺。
  这些承诺是被信任的旁支——它们要么在更深处有条目可重算，要么本身就是
  剪枝边界（空承诺或被查询键自己的叶子）。

验证器严格拒绝：重复坐标、坐标越界/错深度、叶子条目出现在内部层、
不可从根到达的无关条目、同坐标互相矛盾的父子承诺、空承诺与实体条目并存、
乱序/非 canonical 编码、重复查询、查询与叶子键不匹配、缺失/空值混淆、
以及任何隐式版本转换。
"""

from __future__ import annotations

from dataclasses import dataclass

from .encoding import EncodingError, Reader, blob, index_value, u8, u16, u32, u64
from .hashutil import (
    HASH_SIZE,
    bit_at,
    empty_hashes,
    hash_internal,
    hash_leaf,
    key_path,
)
from .store import LeafRecord, NodeRecord, NodeStore

PROOF_MAGIC = b"SMTBPROF"  # Sparse Merkle Tree Batch Proof
PROOF_VERSION = 1

# 查询的期望状态（显式区分"键缺失"与"值为空"）。
QUERY_ABSENT = 0   # 断言键未登记：叶槽承诺必须 == empty_hash(0)
QUERY_PRESENT = 1  # 断言键已登记：必须给出叶子，值可以是 b""

# 证明条目类型（与哈希域标签独立的一层线格式类型）。
KIND_EMPTY = 0
KIND_LEAF = 1
KIND_NODE = 2


class ProofError(ValueError):
    """证明验证失败（结构非法、矛盾、越界、版本不符等统一类型）。"""


@dataclass(frozen=True)
class Query:
    """单个查询：对 ``key`` 的状态断言（版本在证明头统一给出）。"""

    kind: int          # QUERY_ABSENT / QUERY_PRESENT
    key: bytes

    def __post_init__(self) -> None:
        if self.kind not in (QUERY_ABSENT, QUERY_PRESENT):
            raise EncodingError("未知查询类型")
        if not isinstance(self.key, (bytes, bytearray)) or len(self.key) == 0:
            raise EncodingError("查询键必须是非空 bytes")
        object.__setattr__(self, "key", bytes(self.key))


@dataclass(frozen=True)
class ProofEntry:
    """剪枝树中的一个节点条目，坐标为 (level, index)。"""

    level: int         # 0=根层，depth=叶槽层
    index: int         # 该层从左到右的节点序号（0 .. 2**level-1，MSB-first 路径推出）
    kind: int          # KIND_EMPTY / KIND_LEAF / KIND_NODE
    # kind == KIND_LEAF 时使用 key/value；KIND_NODE 时使用 left/right；
    # KIND_EMPTY 时全部为 None。
    key: bytes | None = None
    value: bytes | None = None
    left: bytes | None = None
    right: bytes | None = None

    def sort_key(self) -> tuple[int, int, int]:
        return (self.level, self.index, self.kind)


def _path_index_at(path: bytes, level: int) -> int:
    """路径在第 ``level`` 层所在节点的序号（前 level 个 MSB 位拼成的整数）。"""
    leaf_index = int.from_bytes(path, "big")
    if level == 0:
        return 0
    return leaf_index >> (len(path) * 8 - level)


# --------------------------------------------------------------------------- 证明对象


@dataclass(frozen=True)
class BatchProof:
    depth: int
    version: int          # 显式版本号：验证器只认这个版本，禁止"最新版本"之类隐式转换
    root: bytes           # 该版本的根承诺，验证器重算出的根必须与之逐字节相等
    queries: tuple[Query, ...]
    entries: tuple[ProofEntry, ...]

    # ------------------------------------------------------------- 序列化

    def to_bytes(self) -> bytes:
        """canonical 二进制编码：同证明恒等字节，排序与前缀全部固定。"""
        canonical_queries = sorted(self.queries, key=lambda q: (q.kind, q.key))
        canonical_entries = sorted(self.entries, key=lambda e: e.sort_key())

        out = [
            PROOF_MAGIC,
            u8(PROOF_VERSION),
            u16(self.depth),
            u64(self.version),
            self.root,
            u32(len(canonical_queries)),
        ]
        for q in canonical_queries:
            out.append(u8(q.kind))
            out.append(blob(q.key))
        out.append(u32(len(canonical_entries)))
        for e in canonical_entries:
            out.append(u16(e.level))
            out.append(index_value(e.index))
            out.append(u8(e.kind))
            if e.kind == KIND_EMPTY:
                pass
            elif e.kind == KIND_LEAF:
                out.append(blob(e.key or b""))
                out.append(blob(e.value or b""))
            elif e.kind == KIND_NODE:
                if e.left is None or e.right is None or len(e.left) != HASH_SIZE or len(e.right) != HASH_SIZE:
                    raise EncodingError("NODE 条目缺少孩子承诺")
                out.append(e.left)
                out.append(e.right)
            else:
                raise EncodingError(f"未知条目类型: {e.kind}")
        return b"".join(out)

    @classmethod
    def from_bytes(cls, data: bytes) -> "BatchProof":
        r = Reader(data)
        magic = r.take(len(PROOF_MAGIC))
        if magic != PROOF_MAGIC:
            raise EncodingError("魔数不匹配")
        if r.u8() != PROOF_VERSION:
            raise EncodingError("不支持的证明格式版本")
        depth = r.u16()
        if depth == 0 or depth > 256:
            raise EncodingError("深度非法")
        version = r.u64()
        root = r.hash()

        nq = r.u32()
        queries: list[Query] = []
        seen_q: set[tuple[int, bytes]] = set()
        seen_keys: set[bytes] = set()
        prev_q: tuple[int, bytes] | None = None
        for _ in range(nq):
            kind = r.u8()
            if kind not in (QUERY_ABSENT, QUERY_PRESENT):
                raise EncodingError("查询类型非法")
            key = r.blob()
            if len(key) == 0:
                raise EncodingError("查询键为空")
            marker = (kind, key)
            if marker in seen_q:
                raise EncodingError("重复查询")
            if key in seen_keys:
                raise EncodingError("同一键带有互相冲突的多个状态断言")
            if prev_q is not None and marker < prev_q:
                raise EncodingError("查询未按 canonical 顺序排列")
            seen_q.add(marker)
            seen_keys.add(key)
            prev_q = marker
            queries.append(Query(kind, key))

        ne = r.u32()
        entries: list[ProofEntry] = []
        seen_coord: set[tuple[int, int]] = set()
        prev_coord: tuple[int, int, int] | None = None
        for _ in range(ne):
            level = r.u16()
            index = r.index_value()
            kind = r.u8()
            if level > depth:
                raise EncodingError("条目层级超过树深（放错深度）")
            if index >= (1 << level):
                raise EncodingError("条目索引在该层越界")
            if (level, index) in seen_coord:
                raise EncodingError("重复坐标的条目")
            marker3 = (level, index, kind)
            if prev_coord is not None and marker3 < prev_coord:
                raise EncodingError("条目未按 canonical 顺序排列")
            seen_coord.add((level, index))
            prev_coord = marker3

            if kind == KIND_EMPTY:
                entries.append(ProofEntry(level, index, KIND_EMPTY))
            elif kind == KIND_LEAF:
                if level != depth:
                    raise EncodingError("LEAF 条目必须位于叶槽层（放错深度）")
                lkey = r.blob()
                lval = r.blob()
                if len(lkey) == 0:
                    raise EncodingError("叶子键为空")
                entries.append(ProofEntry(level, index, KIND_LEAF, key=lkey, value=lval))
            elif kind == KIND_NODE:
                if level >= depth:
                    raise EncodingError("NODE 条目不能位于叶槽层（放错深度）")
                left = r.hash()
                right = r.hash()
                entries.append(ProofEntry(level, index, KIND_NODE, left=left, right=right))
            else:
                raise EncodingError(f"未知条目类型: {kind}")
        if not r.eof():
            raise EncodingError("证明尾部有多余字节")
        return cls(depth, version, root, tuple(queries), tuple(entries))


# --------------------------------------------------------------------------- 生成


class MalformedProofInput(Exception):
    """存储侧无法生成形状合法的证明。"""


def build_batch_proof(
    store: NodeStore,
    version: int,
    root: bytes,
    queries: list[Query] | tuple[Query, ...],
) -> BatchProof:
    """从持久化存储生成只含必要共享旁支的批量证明。

    每个查询贡献其根到叶槽的整条坐标路径；共前缀部分在 ``entries`` 中
    按坐标自然合并，因此共享旁支只编码一次。
    """
    if not queries:
        raise ValueError("批量证明至少包含一个查询")
    qlist = list(queries)
    if len({(q.kind, q.key) for q in qlist}) != len(qlist):
        raise ValueError("查询列表存在重复 (kind,key)")
    # 同一键只能有一种状态断言：缺失与已登记互斥，重复键会让结果语义歧义。
    if len({q.key for q in qlist}) != len(qlist):
        raise ValueError("同一键出现了多个互相冲突的查询断言")

    depth = store.depth
    entries: dict[tuple[int, int], ProofEntry] = {}

    def emit(node_hash: bytes, level: int, index: int) -> None:
        coord = (level, index)
        if coord in entries:
            return
        height = depth - level
        if store.is_empty(node_hash, height):
            entries[coord] = ProofEntry(level, index, KIND_EMPTY)
            return
        rec = store.record(node_hash)
        if isinstance(rec, LeafRecord):
            if level != depth:
                raise MalformedProofInput("叶子记录出现在内部层（路径碰撞树不支持批量证明）")
            entries[coord] = ProofEntry(level, index, KIND_LEAF, key=rec.key, value=rec.value)
            return
        assert isinstance(rec, NodeRecord)
        if level >= depth:
            raise MalformedProofInput("内部记录出现在叶槽层")
        entries[coord] = ProofEntry(level, index, KIND_NODE, left=rec.left, right=rec.right)

    for q in qlist:
        path = key_path(q.key, depth)
        node = root
        for level in range(depth + 1):
            index = _path_index_at(path, level)
            emit(node, level, index)
            if level == depth:
                break
            if store.is_empty(node, depth - level):
                # 已到隐式空子树边界：更深的坐标全部由空承诺确定，
                # 不需要任何条目（共享同一边界的查询在此坐标自然去重）。
                break
            rec = store.record(node)
            if not isinstance(rec, NodeRecord):
                raise MalformedProofInput("内部层遇到非 NODE 记录")
            node = rec.right if bit_at(path, level) else rec.left

    proof = BatchProof(
        depth=depth,
        version=version,
        root=root,
        queries=tuple(qlist),
        entries=tuple(entries.values()),
    )
    # 生成即自检：canonical 往返必须逐字节稳定。
    if BatchProof.from_bytes(proof.to_bytes()).to_bytes() != proof.to_bytes():
        raise MalformedProofInput("证明 canonical 往返不稳定")
    return proof


# --------------------------------------------------------------------------- 独立验证器


def verify_batch_proof(
    proof_bytes: bytes,
    *,
    expected_version: int,
    expected_root: bytes,
) -> tuple[bool, dict[bytes, tuple[int, bytes | None]]]:
    """独立验证器：不接触节点存储，只凭证明字节与可信的版本/根承诺判断。

    成功时返回 ``(True, {key: (QUERY_* 状态, 值或 None)})``。任何结构、
    矛盾、深度、版本、根问题都抛 :class:`ProofError`。调用方必须显式给出
    期望版本与期望根——证明里的版本/根与之一致才通过，不存在"取最新根"
    的隐式版本转换。
    """
    try:
        proof = BatchProof.from_bytes(proof_bytes)
    except EncodingError as exc:
        raise ProofError(f"证明编码非法: {exc}") from exc

    if not isinstance(expected_version, int) or expected_version < 0:
        raise ProofError("期望版本必须是非负整数")
    if proof.version != expected_version:
        raise ProofError(
            f"版本不符: 证明声明 v{proof.version}，验证方要求 v{expected_version}（拒绝隐式版本转换）"
        )
    expected_root = bytes(expected_root)
    if len(expected_root) != HASH_SIZE:
        raise ProofError("可信根长度非法")
    if proof.root != expected_root:
        raise ProofError("证明内根承诺与验证方持有的可信根不一致")

    depth = proof.depth
    empty = empty_hashes(depth)
    by_coord = {(e.level, e.index): e for e in proof.entries}

    # 每个查询在 0..depth 各层的坐标集合（MSB-first 路径直接决定，与证明内容无关）。
    query_paths: list[list[tuple[int, int]]] = []
    all_path_coords: set[tuple[int, int]] = set()
    for q in proof.queries:
        path = key_path(q.key, depth)
        coords = [(level, _path_index_at(path, level)) for level in range(depth + 1)]
        query_paths.append(coords)
        all_path_coords.update(coords)

    # 第一遍：形状/深度/叶键绑定，并算出每条目的本地承诺。
    committed: dict[tuple[int, int], bytes] = {}
    for e in proof.entries:
        coord = (e.level, e.index)
        height = depth - e.level
        if e.kind == KIND_EMPTY:
            committed[coord] = empty[height]
        elif e.kind == KIND_LEAF:
            assert e.key is not None and e.value is not None
            leaf_path = key_path(e.key, depth)
            if _path_index_at(leaf_path, depth) != e.index:
                raise ProofError("LEAF 条目索引与其键的路径不一致（叶键绑定被破坏）")
            committed[coord] = hash_leaf(e.key, e.value)
        else:
            assert e.left is not None and e.right is not None
            committed[coord] = hash_internal(e.left, e.right)

    # 根条目必须恰好是 (0,0)，且其重算承诺等于可信根。
    root_commit = committed.get((0, 0))
    if root_commit is None:
        raise ProofError("证明缺少根条目 (0,0)")
    if root_commit != expected_root:
        raise ProofError("根条目重算承诺与可信根不一致（证明自相矛盾）")

    # 第二遍：条目相关性 + 父子承诺一致性。
    # 规则：
    #   * 每个条目都必须落在至少一条查询路径上，否则就是无关节点；
    #   * NODE 的孩子若为隐式空承诺，该坐标要么没有条目，要么只能是同承诺 EMPTY；
    #   * 孩子若非空且坐标在某条查询路径上，必须存在承诺匹配的条目；
    #   * 不在任何查询路径上的非空孩子是剪枝旁支，只保留其信任哈希，不要求条目。
    for e in proof.entries:
        coord = (e.level, e.index)
        if coord not in all_path_coords:
            raise ProofError(f"存在不在任何查询路径上的无关条目 {coord}")
        if e.kind != KIND_NODE:
            continue
        level, index = coord
        assert e.left is not None and e.right is not None
        for side, child_hash in ((0, e.left), (1, e.right)):
            child_coord = (level + 1, index * 2 + side)
            child_height = depth - level - 1
            if child_hash == empty[child_height]:
                if child_coord in committed:
                    child_entry = by_coord[child_coord]
                    if child_entry.kind != KIND_EMPTY or committed[child_coord] != child_hash:
                        raise ProofError(f"坐标 {child_coord} 空承诺与实体条目互相矛盾")
                continue
            if child_coord in all_path_coords:
                child_commit = committed.get(child_coord)
                if child_commit is None:
                    raise ProofError(f"NODE 条目引用了查询路径上缺失的孩子 {child_coord}")
                if child_commit != child_hash:
                    raise ProofError(f"父子承诺在 {child_coord} 处互相矛盾")

    # 第三遍：逐查询沿自己的路径重算，核对终端状态断言（缺失 vs 空值）。
    results: dict[bytes, tuple[int, bytes | None]] = {}
    for q, coords in zip(proof.queries, query_paths):
        path = key_path(q.key, depth)
        node = expected_root
        hit_empty_boundary = False
        for level, coord in enumerate(coords):
            height = depth - level
            if node == empty[height]:
                # 已落入隐式空子树：路径上的剩余坐标全部为空。
                hit_empty_boundary = True
                break
            entry = by_coord.get(coord)
            if entry is None or committed[coord] != node:
                raise ProofError(f"查询 {q.key.hex()} 在 {coord} 缺少承诺匹配的条目")
            if entry.kind == KIND_EMPTY:
                if node != empty[height]:
                    raise ProofError("EMPTY 条目承诺与路径承诺不符")
                hit_empty_boundary = True
                break
            if entry.kind == KIND_LEAF:
                if level != depth or entry.key != q.key:
                    raise ProofError("叶子层级错误或叶子键与查询键不匹配")
                break
            # KIND_NODE：按 MSB-first 方向位取孩子承诺，进入下一层。
            assert entry.left is not None and entry.right is not None
            node = entry.right if bit_at(path, level) else entry.left

        terminal_coord = coords[depth]
        terminal_entry = by_coord.get(terminal_coord)
        if q.kind == QUERY_ABSENT:
            # 缺失：要么在某层撞到空边界，要么终端是 EMPTY；登记叶子（哪怕值
            # 为空）一律拒绝。
            has_leaf = terminal_entry is not None and terminal_entry.kind == KIND_LEAF
            if not hit_empty_boundary and not has_leaf:
                # 没撞空边界也没叶子，说明证明对该查询不完整。
                raise ProofError(f"查询 {q.key.hex()} 的证明不完整，无法判定叶槽状态")
            if has_leaf:
                raise ProofError(
                    f"断言键 {q.key.hex()} 缺失，但叶槽存在登记叶子（值为空也属于已登记）"
                )
            results[q.key] = (QUERY_ABSENT, None)
        else:
            if hit_empty_boundary or terminal_entry is None or terminal_entry.kind == KIND_EMPTY:
                raise ProofError(f"断言键 {q.key.hex()} 已登记，但叶槽为空（键缺失）")
            if terminal_entry.kind != KIND_LEAF or terminal_entry.key != q.key:
                raise ProofError("已登记查询缺少键绑定匹配的 LEAF 条目")
            assert terminal_entry.value is not None
            results[q.key] = (QUERY_PRESENT, terminal_entry.value)

    return True, results
