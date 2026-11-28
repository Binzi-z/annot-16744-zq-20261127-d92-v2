"""规模评估：查询数、证明旁支数、单键更新访问节点、多代快照内存。

从仓库根运行::

    python tools/scale_eval.py

输出：
  * 标准输出 Markdown 表格；
  * scale_metrics.json（机器可读，可复算）；
  * docs/scale_report.md（含方法、实测表与结论的完整报告）。

所有数据来自合成键值；深度默认 256（与生产配置一致），另附小深度完全树对照。
本脚本只用标准库。
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from smt.hashutil import bit_at, common_prefix_len, key_path
from smt.ledger import Ledger
from smt.proof import QUERY_ABSENT, QUERY_PRESENT, Query, build_batch_proof, verify_batch_proof
from smt.store import NodeStore
from smt.synthetic import synthetic_key, synthetic_value

DEPTH = 256
CP_DEPTH = 64          # 受控共前缀实验用较小深度，便于在合理扫描量内凑齐同前缀键
CP_PREFIX_BITS = 8     # 强制共享的前缀位数
CP_SCAN = 40_000       # 扫描合成键数量
CP_BATCH = 8
N_SCALE = [100, 1_000, 5_000, 20_000]
BATCH_SIZES = [1, 2, 4, 8, 16, 32, 64]
MEMORY_CHECKPOINTS = [100, 500, 1_000, 2_000, 5_000]


def _distinct(keys: list[bytes], depth: int) -> list[bytes]:
    seen = set()
    out = []
    for key in keys:
        slot = int.from_bytes(key_path(key, depth), "big") >> (256 - depth)
        if slot not in seen:
            seen.add(slot)
            out.append(key)
    return out


def measure_proof_scaling() -> list[dict]:
    """查询数 Q 对证明条目数、编码字节、共享节省的影响。"""
    ledger = Ledger(depth=DEPTH)
    inserted = _distinct([synthetic_key(i) for i in range(2_000)], DEPTH)
    for i, key in enumerate(inserted):
        ledger.put(key, synthetic_value(i))
    root = ledger.root()

    rows = []
    for q in BATCH_SIZES:
        present = inserted[: q // 2] if q >= 2 else inserted[:1]
        absent = [synthetic_key(1_000_000 + i) for i in range(q - len(present))]
        queries = [Query(QUERY_PRESENT, k) for k in present] + [
            Query(QUERY_ABSENT, k) for k in absent
        ]
        t0 = time.perf_counter()
        proof = build_batch_proof(ledger.store, ledger.version, root, queries)
        build_ms = (time.perf_counter() - t0) * 1_000
        raw = proof.to_bytes()
        t0 = time.perf_counter()
        verify_batch_proof(raw, expected_version=ledger.version, expected_root=root)
        verify_ms = (time.perf_counter() - t0) * 1_000

        # 不共享基线：每个查询单独出证，条目数直接相加。
        separate_entries = 0
        for single in queries:
            separate_entries += len(
                build_batch_proof(ledger.store, ledger.version, root, [single]).entries
            )
        rows.append(
            {
                "queries": q,
                "present": len(present),
                "absent": len(absent),
                "entries": len(proof.entries),
                "entries_per_query": round(len(proof.entries) / q, 2),
                "separate_proof_entries": separate_entries,
                "shared_saving_pct": round(100 * (1 - len(proof.entries) / separate_entries), 1),
                "encoded_bytes": len(raw),
                "build_ms": round(build_ms, 3),
                "verify_ms": round(verify_ms, 3),
            }
        )
    return rows


def measure_update_cost() -> list[dict]:
    """单键更新访问/新建节点数随树规模的变化（必须被 D+1 钳制，与 N 无关）。

    三种操作各自打到语义正确的键：
      * 插入：一个从未登记的远端新键（路径前段稀疏，读取少、新建多）；
      * 覆盖：本轮生长中刚登记、始终存活的键（整条路径已实体化，读取满 D+1）；
      * 撤回：本轮专门插入后立即撤回的键（读取满 D+1，塌缩使新建很少）。
    """
    store = NodeStore(DEPTH)
    root = store.empty_root
    rows = []
    grown = 0
    for target in N_SCALE:
        while grown < target:
            root = store.put(root, synthetic_key(grown), synthetic_value(grown))
            grown += 1

        # 1) 远端新键插入
        fresh = synthetic_key(8_000_000 + target)
        root = store.put(root, fresh, b"new")
        insert_access = store.last_update_accesses
        insert_created = store.last_update_created

        # 2) 覆盖一个确定存活的键（生长阶段最后登记的键）
        live_key = synthetic_key(target - 1)
        root = store.put(root, live_key, b"overwritten")
        overwrite_access = store.last_update_accesses
        overwrite_created = store.last_update_created

        # 3) 撤回本轮新插入的键（存活 -> 缺失），不污染后续轮次的存活集合
        root = store.delete(root, fresh)
        delete_access = store.last_update_accesses
        delete_created = store.last_update_created

        rows.append(
            {
                "live_keys": target,
                "insert_accesses": insert_access,
                "insert_created": insert_created,
                "overwrite_accesses": overwrite_access,
                "overwrite_created": overwrite_created,
                "delete_accesses": delete_access,
                "delete_created": delete_created,
                "bound_d_plus_1": DEPTH + 1,
                "full_tree_nodes_infeasible": 2 ** (DEPTH + 1) - 1,
            }
        )
    return rows


def _reachable_count(store: NodeStore, root: bytes) -> int:
    """诊断用：从某根遍历实体化节点数（不是更新路径，仅用于内存统计）。"""
    from smt.store import LeafRecord, NodeRecord

    empty_set = {store.empty_hash(h) for h in range(DEPTH + 1)}
    seen = set()
    stack = [root]
    while stack:
        node = stack.pop()
        if node in seen or node in empty_set:
            continue
        seen.add(node)
        rec = store.record(node)
        if isinstance(rec, NodeRecord):
            stack.extend((rec.left, rec.right))
    return len(seen)


def _deep_size(obj, memo: set[int]) -> int:
    if id(obj) in memo:
        return 0
    memo.add(id(obj))
    total = sys.getsizeof(obj)
    if isinstance(obj, dict):
        for k, v in obj.items():
            total += _deep_size(k, memo) + _deep_size(v, memo)
    elif isinstance(obj, (list, tuple, set)):
        for item in obj:
            total += _deep_size(item, memo)
    elif hasattr(obj, "__dict__"):
        total += _deep_size(vars(obj), memo)
    return total


def measure_snapshot_memory() -> list[dict]:
    """多代快照：内容寻址共享存储 vs 每代整树快照的内存上界。"""
    ledger = Ledger(depth=DEPTH)
    rows = []
    for g in range(1, MEMORY_CHECKPOINTS[-1] + 1):
        ledger.put(synthetic_key(g), synthetic_value(g))
        if g in MEMORY_CHECKPOINTS:
            reachable = _reachable_count(ledger.store, ledger.root())
            records = ledger.record_count()
            store_bytes = _deep_size(ledger.store._records, set())
            roots_bytes = _deep_size(list(ledger.roots()), set())
            events_bytes = _deep_size(list(ledger.events), set())
            # 朴素基线（上界）：每代都复制当前可达节点集合。
            naive_upper_bytes = g * reachable * 64  # 每条记录约 64B（哈希键+两孩子/键值）
            rows.append(
                {
                    "generations": g,
                    "materialized_records": records,
                    "reachable_from_latest_root": reachable,
                    "store_bytes_est": store_bytes,
                    "roots_bytes_est": roots_bytes,
                    "events_bytes_est": events_bytes,
                    "naive_snapshot_upper_bytes": naive_upper_bytes,
                    "sharing_factor_vs_naive": round(naive_upper_bytes / max(store_bytes, 1), 1),
                }
            )
    return rows


def measure_common_prefix_batch() -> dict:
    """受控共前缀实验：凑齐前 CP_PREFIX_BITS 位相同的一组键，测量共享旁支节省。"""
    buckets: dict[int, list[bytes]] = {}
    for i in range(CP_SCAN):
        key = synthetic_key(500_000 + i)
        path = key_path(key, CP_DEPTH)
        prefix = 0
        for level in range(CP_PREFIX_BITS):
            prefix = (prefix << 1) | bit_at(path, level)
        buckets.setdefault(prefix, []).append(key)
    bucket = max(buckets.values(), key=len)
    chosen = bucket[:CP_BATCH]
    # 确认两两公共前缀至少达到指定位数。
    base_path = key_path(chosen[0], CP_DEPTH)
    cpl = min(common_prefix_len(base_path, key_path(k, CP_DEPTH), CP_DEPTH) for k in chosen)

    ledger = Ledger(depth=CP_DEPTH)
    for key in chosen:
        ledger.put(key, b"shared-prefix")
    root = ledger.root()
    queries = [Query(QUERY_PRESENT, k) for k in chosen]
    merged = build_batch_proof(ledger.store, ledger.version, root, queries)
    separate = sum(
        len(build_batch_proof(ledger.store, ledger.version, root, [q]).entries) for q in queries
    )
    ok, _ = verify_batch_proof(
        merged.to_bytes(), expected_version=ledger.version, expected_root=root
    )
    assert ok
    return {
        "depth": CP_DEPTH,
        "forced_shared_prefix_bits": CP_PREFIX_BITS,
        "observed_min_common_prefix_bits": cpl,
        "batch_size": len(chosen),
        "merged_entries": len(merged.entries),
        "separate_proof_entries": separate,
        "shared_saving_pct": round(100 * (1 - len(merged.entries) / separate), 1),
        "entries_per_query": round(len(merged.entries) / len(chosen), 2),
        "separate_entries_per_query": round(separate / len(chosen), 2),
    }


def measure_small_depth_reference() -> dict:
    """小深度完全树对照：实体化节点占全树节点的比例（稀疏性）。"""
    depth = 12
    store = NodeStore(depth)
    root = store.empty_root
    n = 64
    for i in range(n):
        root = store.put(root, synthetic_key(i), synthetic_value(i))
    return {
        "depth": depth,
        "full_tree_nodes": 2 ** (depth + 1) - 1,
        "leaf_slots": 2**depth,
        "live_keys": n,
        "materialized_records": store.record_count,
        "materialized_pct": round(100 * store.record_count / (2 ** (depth + 1) - 1), 2),
    }


def md_table(rows: list[dict], columns: list[tuple[str, str]]) -> str:
    header = "| " + " | ".join(title for title, _ in columns) + " |"
    sep = "| " + " | ".join("---" for _ in columns) + " |"
    body = [
        "| " + " | ".join(str(row[key]) for _, key in columns) + " |" for row in rows
    ]
    return "\n".join([header, sep, *body])


def main() -> None:
    print("[1/4] 证明规模随查询数变化 ...")
    proof_rows = measure_proof_scaling()
    print("[2/5] 单键更新访问节点 ...")
    update_rows = measure_update_cost()
    print("[3/5] 多代快照内存 ...")
    memory_rows = measure_snapshot_memory()
    print("[4/5] 小深度完全树对照 ...")
    small = measure_small_depth_reference()
    print("[5/5] 受控共前缀批查 ...")
    cp = measure_common_prefix_batch()

    metrics = {
        "depth": DEPTH,
        "proof_scaling": proof_rows,
        "update_cost": update_rows,
        "snapshot_memory": memory_rows,
        "small_depth_reference": small,
        "common_prefix_batch": cp,
    }
    Path("scale_metrics.json").write_text(
        json.dumps(metrics, indent=2, ensure_ascii=False), encoding="utf-8"
    )

    report = f"""# 规模评估报告（固定深度稀疏 Merkle 树）

- 深度 D = {DEPTH}（SHA256 路径，MSB-first），哈希 32 字节；
- 全部输入为确定性合成键值（`smt.synthetic`），无外部数据；
- 实测机器：Windows + Python 3.12 标准库，单进程；时间数仅作同机相对参考。

## 1. 查询数与证明旁支数

批量证明只带必要共享旁支：共前缀坐标在多个查询间只编码一次。
`separate_proof_entries` 是每个查询单独出证后的条目总数（不共享基线），
`shared_saving_pct` 为批量证明相对该基线节省的比例。

{md_table(proof_rows, [
    ("查询数 Q", "queries"),
    ("存在/缺失", "present"),
    ("", "absent"),
    ("证明条目", "entries"),
    ("条/查询", "entries_per_query"),
    ("不共享基线条目", "separate_proof_entries"),
    ("共享节省%", "shared_saving_pct"),
    ("编码字节", "encoded_bytes"),
    ("构建ms", "build_ms"),
    ("验证ms", "verify_ms"),
])}

要点：单查询证明的条目数约为 D+1；Q 增大时条目数亚线性增长，
共前缀越深节省越明显；编码字节随条目线性，验证不接触节点存储。

### 1.1 受控共前缀批查（共享旁支的真实收益）

深度 {cp['depth']} 下，从合成键里筛出前 {cp['forced_shared_prefix_bits']} 位路径完全
相同的 {cp['batch_size']} 个键（实测最小公共前缀 {cp['observed_min_common_prefix_bits']} 位），
对这批键一起出证，与"每键单独出证再相加"对比：

{md_table([cp], [
    ("批大小", "batch_size"),
    ("共享前缀位", "observed_min_common_prefix_bits"),
    ("合并条目", "merged_entries"),
    ("单独条目合计", "separate_proof_entries"),
    ("合并 条/查询", "entries_per_query"),
    ("单独 条/查询", "separate_entries_per_query"),
    ("共享节省%", "shared_saving_pct"),
])}

随机分布的键在根附近即分叉，所以 1 节的随机批次节省很小；当查询键真实共享
长前缀（同一前缀子树内的批量取证）时，共享旁支只编码一次，节省随公共前缀
深度线性放大——这正是"只带必要共享旁支"的设计目标。

## 2. 单键更新访问节点（禁止遍历全树）

每次插入/覆盖/撤回只沿根到叶槽的一条路径，访问与新建节点数被 D+1 钳制，
与现存键总数 N 无关。对照"稠密完全树节点数"可见全树遍历在 D=256 下不可行。
"访问"=沿路径读取的已存储节点；"新建"=写时复制实际创建的节点
（空孩子不实体化、双空子树塌缩，因此新建常小于 D+1）。

{md_table(update_rows, [
    ("现存键 N", "live_keys"),
    ("插入访问", "insert_accesses"),
    ("插入新建", "insert_created"),
    ("覆盖访问", "overwrite_accesses"),
    ("覆盖新建", "overwrite_created"),
    ("撤回访问", "delete_accesses"),
    ("撤回新建", "delete_created"),
    ("上界 D+1", "bound_d_plus_1"),
])}

稠密完全树节点数 2^(D+1)-1 = {update_rows[0]['full_tree_nodes_infeasible']:.3e}，
本实现单键更新访问量恒为 O(D)={DEPTH} 量级，二者无关。

## 3. 持有多代快照的内存

写时复制 + 内容寻址：未改动子树跨代共享，存储只保留"曾经创建过的唯一节点"。
朴素基线按"每代复制当前可达节点集合"估算上界（每节点约 64B）。

{md_table(memory_rows, [
    ("代数 G", "generations"),
    ("实体化记录", "materialized_records"),
    ("最新根可达", "reachable_from_latest_root"),
    ("存储字节估", "store_bytes_est"),
    ("根列表字节", "roots_bytes_est"),
    ("事件日志字节", "events_bytes_est"),
    ("朴素基线上界", "naive_snapshot_upper_bytes"),
    ("共享倍数", "sharing_factor_vs_naive"),
])}

记录数随 G 近似线性（每代新增 ≤ D+1，且共前缀/同值叶子进一步去重），
而朴素每代快照按 G 倍膨胀；代数越多，内容寻址的共享优势越大。

## 4. 小深度完全树对照（稀疏性）

深度 {small['depth']} 的完全树共有 {small['full_tree_nodes']} 个节点、
{small['leaf_slots']} 个叶槽；仅登记 {small['live_keys']} 个键时，
稀疏实现只实体化 {small['materialized_records']} 个节点
（{small['materialized_pct']}%），其余全部由确定性空承诺隐式表示。

## 5. 结论与边界

- 查询侧：批量证明条目 O(Q·D) 上界，实际因共享旁支显著更低；编码唯一且定宽前缀。
- 更新侧：单键插入/覆盖/撤回严格 O(D) 访问、O(D) 新建，不遍历整棵树。
- 内存侧：多代共享同一内容寻址存储，占用 O(唯一节点数)，与代数解耦；
  根列表与事件日志各 O(G)，是保留可复算历史的最小附加成本。
- 复算口径：重放事件日志必须逐字节复现每代根（见
  `HistoryAndReplayTests.test_event_log_replay_reproduces_every_root`）。
"""
    Path("docs").mkdir(exist_ok=True)
    Path("docs/scale_report.md").write_text(report, encoding="utf-8")
    print("\n已写入 scale_metrics.json 与 docs/scale_report.md")


if __name__ == "__main__":
    main()
