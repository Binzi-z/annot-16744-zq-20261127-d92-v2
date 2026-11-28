"""端到端演示：登记 -> 撤回/重登 -> 批量证明 -> 独立验证 -> 历史版本 -> 日志重放。

从仓库根运行::

    python tools/demo.py
"""

from __future__ import annotations

import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from smt.ledger import Ledger
from smt.proof import (
    QUERY_ABSENT,
    QUERY_PRESENT,
    ProofError,
    Query,
    build_batch_proof,
    verify_batch_proof,
)
from smt.synthetic import synthetic_key

DEPTH = 12


def main() -> None:
    ledger = Ledger(depth=DEPTH)
    k_a, k_b, k_c, k_gone = (synthetic_key(i) for i in range(4))

    ledger.put(k_a, b"digest-A")
    ledger.put(k_b, b"")              # 登记空值：与"缺失"不同
    version_with_empty_b = ledger.version
    ledger.put(k_c, b"digest-C")
    ledger.delete(k_b)                # 撤回
    ledger.put(k_b, b"digest-B2")     # 重登
    head = ledger.version

    print(f"深度={DEPTH}  当前版本=v{head}  历史版本数={len(ledger.roots())}")
    print(f"k_a 状态={ledger.status_text(k_a, head)}")
    print(f"k_b 状态={ledger.status_text(k_b, head)}（撤回后重登）")
    print(f"k_gone 状态={ledger.status_text(k_gone, head)}（从未登记）")

    # 当前版本：同一批既查存在又查缺失（含空值语义）。
    root = ledger.root(head)
    queries = [
        Query(QUERY_PRESENT, k_a),
        Query(QUERY_PRESENT, k_b),
        Query(QUERY_ABSENT, k_gone),
    ]
    proof = build_batch_proof(ledger.store, head, root, queries)
    raw = proof.to_bytes()
    ok, results = verify_batch_proof(raw, expected_version=head, expected_root=root)
    print(f"\n批量证明: 条目数={len(proof.entries)} 编码字节={len(raw)} 验证通过={ok}")
    for key, (status, value) in results.items():
        label = "PRESENT" if status == QUERY_PRESENT else "ABSENT"
        print(f"  {key.hex()[:12]}... -> {label}, value={None if value is None else value.hex()[:16]}")

    # 历史版本：k_b 在当时登记的是空值，k_c 尚未登记。
    old_root = ledger.root(version_with_empty_b)
    old_proof = build_batch_proof(
        ledger.store,
        version_with_empty_b,
        old_root,
        [Query(QUERY_PRESENT, k_b), Query(QUERY_ABSENT, k_c)],
    )
    ok, old_results = verify_batch_proof(
        old_proof.to_bytes(), expected_version=version_with_empty_b, expected_root=old_root
    )
    print(
        f"\n历史版本 v{version_with_empty_b} 证明通过={ok}; "
        f"k_b 当时值={old_results[k_b][1]!r}, k_c 缺失={old_results[k_c][0] == QUERY_ABSENT}"
    )

    # 隐式版本转换必须被拒：拿 v1 的证明去要求 head 版本。
    try:
        verify_batch_proof(old_proof.to_bytes(), expected_version=head, expected_root=old_root)
        print("\n错误：隐式版本转换未被拒绝！")
    except ProofError as exc:
        print(f"\n隐式版本转换被正确拒绝: {exc}")

    # 事件日志重放：逐字节复现全部历史根。
    with tempfile.TemporaryDirectory() as tmp:
        log_path = Path(tmp) / "events.log"
        ledger.write_log(log_path)
        replayed = Ledger.replay_log_file(log_path, depth=DEPTH)
    print(f"\n事件日志重放复算全部根一致: {ledger.diff_roots(replayed)}")


if __name__ == "__main__":
    main()
