"""版本化账本：显式根版本、撤回/重登、事件日志可复算。

版本语义
========

* 版本号从 0 开始单调递增；版本 0 是空树（根 = ``empty_hash(depth)``），
  每次 :meth:`Ledger.put` / :meth:`Ledger.delete` 产生一个新版本。
* 每个版本同时保存 **版本号与根承诺**。验证时必须同时显式提供二者；
  "给我最新版本的证明"这类隐式版本转换在验证器侧直接判证据不足。
* 所有写操作按顺序进入只追加事件日志（canonical JSON 行）。把日志从零
  重放到一个全新的 :class:`~smt.store.NodeStore`，必须逐字节复现每一代根——
  这就是"可复算语义"的验收口径。
* 重登（撤回后再次登记同一键）天然受支持：内容寻址存储里叶子按
  ``H_leaf(key,value)`` 去重，重登相同值会复用原叶子记录。
"""

from __future__ import annotations

import json
from dataclasses import dataclass, field
from pathlib import Path

from .hashutil import DEFAULT_DEPTH
from .store import MISSING, NodeStore

EVENT_PUT = "put"
EVENT_DELETE = "delete"


@dataclass(frozen=True)
class LedgerEvent:
    seq: int
    kind: str          # EVENT_PUT / EVENT_DELETE
    key: bytes
    value: bytes | None  # delete 时为 None

    def to_logline(self) -> str:
        payload = {
            "seq": self.seq,
            "op": self.kind,
            "key_hex": self.key.hex(),
            "value_hex": None if self.value is None else self.value.hex(),
        }
        return json.dumps(payload, sort_keys=True, separators=(",", ":"))

    @classmethod
    def from_logline(cls, line: str) -> "LedgerEvent":
        row = json.loads(line)
        if row["op"] not in (EVENT_PUT, EVENT_DELETE):
            raise ValueError(f"未知日志事件: {row['op']}")
        value = None if row["value_hex"] is None else bytes.fromhex(row["value_hex"])
        return cls(seq=int(row["seq"]), kind=row["op"], key=bytes.fromhex(row["key_hex"]), value=value)


@dataclass
class Ledger:
    depth: int = DEFAULT_DEPTH
    store: NodeStore = field(init=False)
    _roots: list[bytes] = field(init=False, default_factory=list)
    _events: list[LedgerEvent] = field(init=False, default_factory=list)

    def __post_init__(self) -> None:
        self.store = NodeStore(self.depth)
        # 版本 0：空树。
        self._roots.append(self.store.empty_root)

    # ------------------------------------------------------------------ 版本

    @property
    def version(self) -> int:
        """当前最新版本号（初始为 0）。"""
        return len(self._roots) - 1

    def root(self, version: int | None = None) -> bytes:
        """取指定版本的根。``version=None`` 仅用于账本内部便利，绝不用于证明验证。"""
        if version is None:
            version = self.version
        if not 0 <= version <= self.version:
            raise KeyError(f"版本 {version} 不存在（现有 0..{self.version}）")
        return self._roots[version]

    def roots(self) -> tuple[bytes, ...]:
        return tuple(self._roots)

    @property
    def events(self) -> tuple[LedgerEvent, ...]:
        return tuple(self._events)

    # ------------------------------------------------------------------ 读写

    def get(self, key: bytes, version: int | None = None) -> tuple[str, bytes | None]:
        return self.store.get(self.root(version), key)

    def put(self, key: bytes, value: bytes) -> int:
        """登记 ``key -> value``，返回新版本号。"""
        if not isinstance(value, (bytes, bytearray)):
            raise TypeError("值必须是 bytes（空 bytes 表示登记空值，与缺失不同）")
        new_root = self.store.put(self.root(), bytes(key), bytes(value))
        if new_root != self.root():
            self._roots.append(new_root)
            self._events.append(LedgerEvent(len(self._events), EVENT_PUT, bytes(key), bytes(value)))
        else:
            # 同值重复写入：状态不变，仍记录事件但不产生新版本。
            self._events.append(LedgerEvent(len(self._events), EVENT_PUT, bytes(key), bytes(value)))
        return self.version

    def delete(self, key: bytes) -> int:
        """撤回 ``key``，返回新版本号。键缺失时抛 :class:`KeyError`。"""
        new_root = self.store.delete(self.root(), bytes(key))
        self._roots.append(new_root)
        self._events.append(LedgerEvent(len(self._events), EVENT_DELETE, bytes(key), None))
        return self.version

    # ------------------------------------------------------------------ 日志

    def write_log(self, path: str | Path) -> None:
        Path(path).write_text(
            "\n".join(e.to_logline() for e in self._events) + ("\n" if self._events else ""),
            encoding="utf-8",
        )

    @classmethod
    def replay(cls, events: list[LedgerEvent] | tuple[LedgerEvent, ...], depth: int = DEFAULT_DEPTH) -> "Ledger":
        """从事件序列从零复算账本；seq 必须连续，否则拒绝（日志不可跳版本）。"""
        ledger = cls(depth=depth)
        for expected_seq, event in enumerate(events):
            if event.seq != expected_seq:
                raise ValueError(f"事件 seq 不连续: 期望 {expected_seq}，实际 {event.seq}")
            if event.kind == EVENT_PUT:
                assert event.value is not None
                ledger.put(event.key, event.value)
            else:
                ledger.delete(event.key)
        return ledger

    @classmethod
    def replay_log_file(cls, path: str | Path, depth: int = DEFAULT_DEPTH) -> "Ledger":
        lines = [ln for ln in Path(path).read_text(encoding="utf-8").splitlines() if ln.strip()]
        return cls.replay([LedgerEvent.from_logline(ln) for ln in lines], depth=depth)

    def diff_roots(self, other: "Ledger") -> bool:
        """两代账本的逐版本根是否逐字节一致（复算验收用）。"""
        return self._roots == other._roots

    # ------------------------------------------------------------------ 统计

    def record_count(self) -> int:
        return self.store.record_count

    def status_text(self, key: bytes, version: int) -> str:
        status, value = self.get(key, version)
        if status == MISSING:
            return "MISSING"
        return "PRESENT(empty)" if value == b"" else f"PRESENT({value.hex()})"
