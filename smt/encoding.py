"""证明的唯一（canonical）二进制编码。

编码目标
========

同一个证明在任何机器、任何 Python 进程下序列化结果**逐字节一致**：

* 所有整数用定宽大端（``u8``/``u16``/``u32``/``u64``），无符号、无变长歧义；
* 所有变长字节串用 ``u32be 长度前缀 + 原文``，自界定、无填充；
* 哈希定宽 32 字节；
* 条目按 ``(level 升序, 索引升序, kind 升序)`` 排序后写入，
  解码时再次校验顺序——乱序即拒绝，杜绝"同一证明多份编码"；
* 查询按 ``(期望状态, 键)`` 排序去重；重复查询直接拒绝。

编码片段复用在证明头与条目上，验证器只接受这套字节布局，不接受任何
JSON/字典等宽松格式。
"""

from __future__ import annotations

from .hashutil import HASH_SIZE


class EncodingError(ValueError):
    """证明字节流非法或违反 canonical 约束。"""


def u8(value: int) -> bytes:
    if not 0 <= value <= 0xFF:
        raise EncodingError(f"u8 越界: {value!r}")
    return value.to_bytes(1, "big")


def u16(value: int) -> bytes:
    if not 0 <= value <= 0xFFFF:
        raise EncodingError(f"u16 越界: {value!r}")
    return value.to_bytes(2, "big")


def u32(value: int) -> bytes:
    if not 0 <= value <= 0xFFFFFFFF:
        raise EncodingError(f"u32 越界: {value!r}")
    return value.to_bytes(4, "big")


def u64(value: int) -> bytes:
    if not 0 <= value <= 0xFFFFFFFFFFFFFFFF:
        raise EncodingError(f"u64 越界: {value!r}")
    return value.to_bytes(8, "big")


def blob(data: bytes) -> bytes:
    if not isinstance(data, (bytes, bytearray)):
        raise EncodingError("blob 只接受 bytes")
    return u32(len(data)) + bytes(data)


def index_value(value: int) -> bytes:
    """节点索引的 canonical 编码：u16 长度前缀 + 最短大端表示。

    深度可达 256，叶槽序号是 256 位整数，无法塞进定宽 u64；最短大端
    （0 编码为零长度）保证每个非负整数只有一种字节表示，仍自界定、可排序。
    """
    if not isinstance(value, int) or value < 0:
        raise EncodingError("索引必须是非负整数")
    body = value.to_bytes((value.bit_length() + 7) // 8, "big") if value else b""
    if len(body) > 0xFFFF:
        raise EncodingError("索引过长")
    return u16(len(body)) + body


class Reader:
    """带边界检查的游标读取器：任何越界读取都抛 :class:`EncodingError`。"""

    def __init__(self, data: bytes):
        self.data = bytes(data)
        self.pos = 0

    def take(self, n: int) -> bytes:
        if n < 0 or self.pos + n > len(self.data):
            raise EncodingError("证明被截断")
        chunk = self.data[self.pos : self.pos + n]
        self.pos += n
        return chunk

    def u8(self) -> int:
        return self.take(1)[0]

    def u16(self) -> int:
        return int.from_bytes(self.take(2), "big")

    def u32(self) -> int:
        return int.from_bytes(self.take(4), "big")

    def u64(self) -> int:
        return int.from_bytes(self.take(8), "big")

    def hash(self) -> bytes:
        out = self.take(HASH_SIZE)
        return out

    def blob(self) -> bytes:
        n = self.u32()
        return self.take(n)

    def index_value(self) -> int:
        n = self.u16()
        body = self.take(n)
        return int.from_bytes(body, "big")

    def eof(self) -> bool:
        return self.pos == len(self.data)
