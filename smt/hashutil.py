"""哈希原语与节点类型的域隔离。

设计要点
========

1. **域隔离（domain separation）**：三类节点用不同的单字节域标签进入哈希，
   内部节点、叶子、空节点的哈希永不串味::

       H_EMPTY(h) = SHA256( 0x00 || u32be(h) )                 # 深度 h 的空子树
       H_leaf(k,v) = SHA256( 0x01 || u32be(|k|) || k || L(v) )  # 登记的叶子
       H_node(l,r) = SHA256( 0x02 || l || r )                   # 内部节点

   所有长度都显式编码（定宽或长度前缀），不存在拼接歧义，因此也不存在
   "把一段内部节点输入伪装成叶子输入" 的碰撞路径。

2. **空子树哈希**：``empty_hash(0)`` 是深度 0 空槽（"未登记"）的承诺；
   ``empty_hash(h+1) = H_node(empty_hash(h), empty_hash(h))``，整棵空树
   在深度 D 的根是完全确定的，不依赖任何存储。

3. **叶键绑定**：叶子哈希同时绑定键和值。证明一个叶子时必须重新计算
   ``H_leaf(被查询键, 值)``，因此证明无法把另一个键的叶子挪过来。

4. **位序**：键先过一次 SHA256 得到 D 位路径，从摘要最高有效位（MSB）
   开始依次作为第 0..D-1 层的方向位，0 走左子、1 走右子。MSB-first 是
   唯一约定，路径位与层坐标严格对应，放错深度会被验证器拒绝。

键缺失与值为空是两种状态：未登记的槽承诺为 ``empty_hash(0)``；
登记了空值 ``b""`` 的键是真叶子，承诺为 ``H_leaf(k, b"")``，两者哈希不同。
"""

from __future__ import annotations

import hashlib

HASH_SIZE = 32
DEFAULT_DEPTH = 256

# 域标签：不同节点类型永不复用同一个哈希前缀。
_DOMAIN_EMPTY = 0x00
_DOMAIN_LEAF = 0x01
_DOMAIN_INTERNAL = 0x02


def _u32be(value: int) -> bytes:
    """无符号 32 位大端定宽编码（长度前缀/深度标记）。"""
    if not 0 <= value <= 0xFFFFFFFF:
        raise ValueError(f"u32 越界: {value!r}")
    return value.to_bytes(4, "big")


def _sha256(data: bytes) -> bytes:
    return hashlib.sha256(data).digest()


def hash_leaf(key: bytes, value: bytes) -> bytes:
    """登记叶子的承诺：域标签 0x01 + 长度前缀的键 + 长度前缀的值。"""
    if not isinstance(key, (bytes, bytearray)) or not isinstance(value, (bytes, bytearray)):
        raise TypeError("键和值都必须是 bytes")
    payload = (
        bytes([_DOMAIN_LEAF])
        + _u32be(len(key))
        + bytes(key)
        + _encode_leaf_value(bytes(value))
    )
    return _sha256(payload)


def _encode_leaf_value(value: bytes) -> bytes:
    """叶子值的自界定编码。

    用一个存在位区分"值为空"与普通值，再加长度前缀：
    空值 -> ``0x00``；非空 -> ``0x01 || u32be(n) || value``。
    这样 ``H_leaf(k, b"")`` 与任何非空值的编码都不会撞前缀。
    """
    if len(value) == 0:
        return b"\x00"
    return b"\x01" + _u32be(len(value)) + value


def hash_internal(left: bytes, right: bytes) -> bytes:
    """内部节点的承诺：域标签 0x02 + 定宽的左/右子哈希（左右有序）。"""
    if len(left) != HASH_SIZE or len(right) != HASH_SIZE:
        raise ValueError("内部节点的两个孩子都必须是 32 字节哈希")
    return _sha256(bytes([_DOMAIN_INTERNAL]) + left + right)


def _empty_marker(height: int) -> bytes:
    """空槽/空子树的域标签承诺：0x00 || u32be(层深度)。

    只有深度 0 的空槽直接用该标记；更深的空子树由内部节点规则递归合并，
    保证"空树在任意深度的承诺"都是确定且无需存储的。
    """
    return _sha256(bytes([_DOMAIN_EMPTY]) + _u32be(height))


def empty_hashes(depth: int) -> list[bytes]:
    """预计算 empty_hash(0..depth)。

    ``empty_hash(0)`` 是未登记槽位的承诺（含深度 0 标记，防止把空槽
    误当成某层空树）；上层按双孩子递归合并。
    """
    if depth < 0:
        raise ValueError("深度不能为负")
    table = [_empty_marker(0)]
    for _height in range(1, depth + 1):
        child = table[-1]
        table.append(hash_internal(child, child))
    return table


def empty_hash(height: int, depth: int = DEFAULT_DEPTH) -> bytes:
    """高度 ``height``（0=叶槽，depth=树根）空子树的确定性承诺。"""
    if not 0 <= height <= depth:
        raise ValueError(f"空树高度 {height} 超出 0..{depth}")
    return empty_hashes(depth)[height]


def key_path(key: bytes, depth: int) -> bytes:
    """把任意长度键映射为 D 位路径摘要（SHA256，MSB-first 取位）。"""
    if depth <= 0 or depth > 256:
        raise ValueError("深度必须在 1..256 之间")
    return _sha256(b"smt-path:v1" + _u32be(len(key)) + bytes(key))


def bit_at(path: bytes, level: int) -> int:
    """路径在第 ``level`` 层的方向位（MSB-first：第 0 位是摘要最高位）。"""
    if level < 0 or level >= len(path) * 8:
        raise IndexError(f"层 {level} 超出路径范围")
    return (path[level >> 3] >> (7 - (level & 7))) & 1


def common_prefix_len(path_a: bytes, path_b: bytes, depth: int) -> int:
    """两条路径的公共前缀位数（最多到 ``depth``）。"""
    for level in range(depth):
        if bit_at(path_a, level) != bit_at(path_b, level):
            return level
    return depth
