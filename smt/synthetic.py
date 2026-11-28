"""确定性合成键值（不使用任何外部数据）。

所有键值都由固定种子经 SHA256 派生，进程间可复现；提供按路径位模式
挑键的工具，方便构造"共前缀""同槽邻键"等测试场景。
"""

from __future__ import annotations

import hashlib

from .hashutil import bit_at, key_path

_DEFAULT_SEED = b"offline-evidence-index/synthetic/v1"


def synthetic_key(index: int, *, seed: bytes = _DEFAULT_SEED) -> bytes:
    """合成键：种子 + 序号的哈希摘要（32 字节，非空、唯一）。"""
    if index < 0:
        raise ValueError("序号必须非负")
    return hashlib.sha256(seed + b"/key/" + index.to_bytes(8, "big")).digest()


def synthetic_value(index: int, *, seed: bytes = _DEFAULT_SEED) -> bytes:
    """合成值：与键独立域派生；``index`` 固定时可复现。"""
    if index < 0:
        raise ValueError("序号必须非负")
    return hashlib.sha256(seed + b"/value/" + index.to_bytes(8, "big")).digest()


def synthetic_empty_value() -> bytes:
    """显式空值（登记空值场景用）。"""
    return b""


def find_key_with_prefix(depth: int, prefix_bits: tuple[int, ...], *, start: int = 0) -> tuple[int, bytes]:
    """暴力找一个路径以指定位模式开头的合成键，返回 ``(序号, 键)``。"""
    index = start
    while True:
        key = synthetic_key(index)
        path = key_path(key, depth)
        if all(bit_at(path, level) == bit for level, bit in enumerate(prefix_bits)):
            return index, key
        index += 1
        if index > 10_000_000:
            raise RuntimeError("未能在合理尝试次数内找到匹配前缀的合成键")


def find_two_keys_shared_prefix(depth: int, shared: int) -> tuple[tuple[int, bytes], tuple[int, bytes]]:
    """找两个路径前 ``shared`` 位完全相同、第 ``shared+1`` 位不同的键。"""
    if shared >= depth:
        raise ValueError("公共前缀长度必须小于深度")
    first_idx, first_key = find_key_with_prefix(depth, ())
    first_path = key_path(first_key, depth)
    prefix = tuple(bit_at(first_path, i) for i in range(shared))
    second_idx, second_key = find_key_with_prefix(depth, prefix, start=first_idx + 1)
    # 确保分叉位确实不同；若相同则继续找。
    while bit_at(key_path(second_key, depth), shared) == bit_at(first_path, shared):
        second_idx, second_key = find_key_with_prefix(depth, prefix, start=second_idx + 1)
    return (first_idx, first_key), (second_idx, second_key)
