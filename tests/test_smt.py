"""SMT 全量测试：参考树差分、共前缀、混合批次、长期历史、恶意证明拒绝。

运行（仓库根目录）::

    python -m unittest discover -s tests -v
"""

from __future__ import annotations

import os
import tempfile
import unittest
from dataclasses import replace

from smt import encoding
from smt.hashutil import bit_at, empty_hashes, hash_internal, hash_leaf, key_path
from smt.ledger import EVENT_DELETE, EVENT_PUT, Ledger, LedgerEvent
from smt.proof import (
    KIND_EMPTY,
    KIND_LEAF,
    KIND_NODE,
    PROOF_MAGIC,
    PROOF_VERSION,
    BatchProof,
    ProofEntry,
    ProofError,
    Query,
    QUERY_ABSENT,
    QUERY_PRESENT,
    build_batch_proof,
    verify_batch_proof,
)
from smt.reference import ReferenceSMT
from smt.store import MISSING, PRESENT, NodeStore, PathCollisionError
from smt.synthetic import (
    find_two_keys_shared_prefix,
    synthetic_empty_value,
    synthetic_key,
    synthetic_value,
)


def make_ledger(depth: int) -> Ledger:
    return Ledger(depth=depth)


def distinct_keys(depth: int, count: int, start: int = 0) -> list[bytes]:
    """取若干叶槽互不冲突的合成键（小深度下主动规避路径碰撞）。"""
    keys: list[bytes] = []
    seen_slots: set[int] = set()
    idx = start
    while len(keys) < count:
        key = synthetic_key(idx)
        slot = int.from_bytes(key_path(key, depth), "big") >> (256 - depth)
        if slot not in seen_slots:
            seen_slots.add(slot)
            keys.append(key)
        idx += 1
    return keys


class ReferenceDifferentialTests(unittest.TestCase):
    """朴素完全树 vs 稀疏实现：逐操作根与逐键状态必须一致。"""

    def test_roots_and_states_match_reference(self):
        depth = 8
        ledger = make_ledger(depth)
        ref = ReferenceSMT(depth)
        keys = distinct_keys(depth, 40)

        # 规划一段包含登记、覆盖、空值、撤回、重登的操作序列。
        ops: list[tuple[str, int]] = []
        for i, key in enumerate(keys):
            ops.append(("put", i))
        for i in range(0, 40, 3):
            ops.append(("delete", i))
        for i in range(0, 20, 2):
            ops.append(("put-empty", i))
        for i in range(5, 25):
            ops.append(("put", i))  # 覆盖/重登
        for i in range(10, 30):
            ops.append(("delete", i))
        for i in range(0, 15):
            ops.append(("put", i))

        for op, i in ops:
            key = keys[i]
            if op == "put":
                value = synthetic_value(i)
                ledger.put(key, value)
                ref.put(key, value)
            elif op == "put-empty":
                ledger.put(key, synthetic_empty_value())
                ref.put(key, b"")
            else:
                if ledger.get(key)[0] == PRESENT:
                    ledger.delete(key)
                    ref.delete(key)
            self.assertEqual(ledger.root(), ref.root(), "稀疏树与参考树根不一致")

        # 全键状态逐一比对。
        for key in keys:
            self.assertEqual(ledger.get(key), ref.get(key))

    def test_empty_tree_root_is_deterministic(self):
        for depth in (1, 4, 16, 256):
            store = NodeStore(depth)
            self.assertEqual(store.empty_root, empty_hashes(depth)[depth])
            ledger = make_ledger(depth)
            self.assertEqual(ledger.version, 0)
            self.assertEqual(ledger.root(0), store.empty_root)

    def test_domain_separation_no_cross_type_collision(self):
        samples = [synthetic_key(i) for i in range(8)]
        leaf_hashes = {hash_leaf(k, synthetic_value(i)) for i, k in enumerate(samples)}
        empty_set = set(empty_hashes(16))
        internals = {hash_internal(hash_leaf(k, b"v"), empty_hashes(16)[0]) for k in samples}
        self.assertFalse(leaf_hashes & empty_set)
        self.assertFalse(internals & leaf_hashes)
        self.assertFalse(internals & empty_set)


class MissingVsEmptyTests(unittest.TestCase):
    def setUp(self):
        self.depth = 12
        self.ledger = make_ledger(self.depth)
        self.k_present = synthetic_key(1)
        self.k_empty = synthetic_key(2)
        self.k_absent = synthetic_key(3)
        self.ledger.put(self.k_present, b"payload")
        self.ledger.put(self.k_empty, b"")

    def test_store_distinguishes_states(self):
        self.assertEqual(self.ledger.get(self.k_present), (PRESENT, b"payload"))
        self.assertEqual(self.ledger.get(self.k_empty), (PRESENT, b""))
        self.assertEqual(self.ledger.get(self.k_absent), (MISSING, None))

    def test_proof_distinguishes_missing_from_empty_value(self):
        root = self.ledger.root()
        proof = build_batch_proof(
            self.ledger.store,
            self.ledger.version,
            root,
            [
                Query(QUERY_PRESENT, self.k_present),
                Query(QUERY_PRESENT, self.k_empty),
                Query(QUERY_ABSENT, self.k_absent),
            ],
        )
        ok, results = verify_batch_proof(
            proof.to_bytes(), expected_version=self.ledger.version, expected_root=root
        )
        self.assertTrue(ok)
        self.assertEqual(results[self.k_present], (QUERY_PRESENT, b"payload"))
        self.assertEqual(results[self.k_empty], (QUERY_PRESENT, b""))
        self.assertEqual(results[self.k_absent], (QUERY_ABSENT, None))

    def test_wrong_assertions_are_rejected(self):
        root = self.ledger.root()
        # 对空值键断言"缺失"——必须拒绝（空值仍是已登记）。
        bad1 = build_batch_proof(
            self.ledger.store, self.ledger.version, root, [Query(QUERY_ABSENT, self.k_empty)]
        )
        with self.assertRaises(ProofError):
            verify_batch_proof(
                bad1.to_bytes(), expected_version=self.ledger.version, expected_root=root
            )
        # 对缺失键断言"已登记"——必须拒绝。
        bad2 = build_batch_proof(
            self.ledger.store, self.ledger.version, root, [Query(QUERY_PRESENT, self.k_absent)]
        )
        with self.assertRaises(ProofError):
            verify_batch_proof(
                bad2.to_bytes(), expected_version=self.ledger.version, expected_root=root
            )

    def test_delete_missing_raises(self):
        with self.assertRaises(KeyError):
            self.ledger.delete(self.k_absent)


class BatchProofTests(unittest.TestCase):
    def setUp(self):
        self.depth = 16
        self.ledger = make_ledger(self.depth)
        self.keys = distinct_keys(self.depth, 12)
        for i, key in enumerate(self.keys):
            self.ledger.put(key, synthetic_value(i) if i % 4 else b"")
        # 撤回其中两个，制造空槽。
        self.ledger.delete(self.keys[1])
        self.ledger.delete(self.keys[5])

    def test_mixed_batch_present_and_absent(self):
        root = self.ledger.root()
        present_keys = [k for i, k in enumerate(self.keys) if i not in (1, 5)]
        absent_keys = [self.keys[1], self.keys[5], synthetic_key(999)]
        queries = [Query(QUERY_PRESENT, k) for k in present_keys]
        queries += [Query(QUERY_ABSENT, k) for k in absent_keys]
        proof = build_batch_proof(self.ledger.store, self.ledger.version, root, queries)
        ok, results = verify_batch_proof(
            proof.to_bytes(), expected_version=self.ledger.version, expected_root=root
        )
        self.assertTrue(ok)
        for k in present_keys:
            self.assertEqual(results[k][0], QUERY_PRESENT)
        for k in absent_keys:
            self.assertEqual(results[k], (QUERY_ABSENT, None))

    def test_common_prefix_shares_siblings(self):
        depth = 20
        ledger = make_ledger(depth)
        (_, ka), (_, kb) = find_two_keys_shared_prefix(depth, shared=8)
        ledger.put(ka, b"a")
        ledger.put(kb, b"b")
        root = ledger.root()

        single_a = build_batch_proof(
            ledger.store, ledger.version, root, [Query(QUERY_PRESENT, ka)]
        )
        single_b = build_batch_proof(
            ledger.store, ledger.version, root, [Query(QUERY_PRESENT, kb)]
        )
        merged = build_batch_proof(
            ledger.store,
            ledger.version,
            root,
            [Query(QUERY_PRESENT, ka), Query(QUERY_PRESENT, kb)],
        )
        # 共享旁支只编码一次：合并证明严格小于两份单独证明的条目之和。
        self.assertLess(
            len(merged.entries), len(single_a.entries) + len(single_b.entries)
        )
        coords = [(e.level, e.index) for e in merged.entries]
        self.assertEqual(len(coords), len(set(coords)), "证明内出现重复坐标")
        ok, _ = verify_batch_proof(
            merged.to_bytes(), expected_version=ledger.version, expected_root=root
        )
        self.assertTrue(ok)

    def test_proof_entries_are_minimal_and_typed(self):
        root = self.ledger.root()
        proof = build_batch_proof(
            self.ledger.store,
            self.ledger.version,
            root,
            [Query(QUERY_PRESENT, self.keys[0]), Query(QUERY_ABSENT, self.keys[1])],
        )
        kinds = {e.kind for e in proof.entries}
        self.assertIn(KIND_NODE, kinds)
        self.assertIn(KIND_LEAF, kinds)
        # LEAF 条目只能在叶槽层；NODE 条目不能在叶槽层。
        for e in proof.entries:
            if e.kind == KIND_LEAF:
                self.assertEqual(e.level, self.depth)
            if e.kind == KIND_NODE:
                self.assertLess(e.level, self.depth)
        # 根条目恒在 (0,0)。
        self.assertIn((0, 0), {(e.level, e.index) for e in proof.entries})

    def test_canonical_roundtrip_is_byte_stable(self):
        root = self.ledger.root()
        proof = build_batch_proof(
            self.ledger.store,
            self.ledger.version,
            root,
            [Query(QUERY_ABSENT, k) for k in self.keys[:4]],
        )
        raw = proof.to_bytes()
        self.assertEqual(BatchProof.from_bytes(raw).to_bytes(), raw)
        # 同一证明对象多次序列化逐字节相等。
        self.assertEqual(proof.to_bytes(), proof.to_bytes())


class CanonicalEncodingTests(unittest.TestCase):
    def _valid_proof(self):
        ledger = make_ledger(8)
        key = synthetic_key(7)
        ledger.put(key, b"v")
        proof = build_batch_proof(
            ledger.store, ledger.version, ledger.root(), [Query(QUERY_PRESENT, key)]
        )
        return ledger, proof

    def test_bad_magic_and_version(self):
        _, proof = self._valid_proof()
        raw = proof.to_bytes()
        with self.assertRaises(ProofError):
            verify_batch_proof(b"X" + raw[1:], expected_version=1, expected_root=proof.root)
        tampered = bytearray(raw)
        tampered[len(PROOF_MAGIC)] = PROOF_VERSION + 1
        with self.assertRaises(ProofError):
            verify_batch_proof(bytes(tampered), expected_version=1, expected_root=proof.root)

    def test_trailing_bytes_rejected(self):
        _, proof = self._valid_proof()
        with self.assertRaises(ProofError):
            verify_batch_proof(
                proof.to_bytes() + b"\x00", expected_version=1, expected_root=proof.root
            )

    def test_truncated_rejected(self):
        _, proof = self._valid_proof()
        raw = proof.to_bytes()
        with self.assertRaises(ProofError):
            verify_batch_proof(raw[:-5], expected_version=1, expected_root=proof.root)

    def test_duplicate_query_rejected(self):
        ledger, proof = self._valid_proof()
        key = proof.queries[0].key
        dup = replace(proof, queries=(Query(QUERY_PRESENT, key), Query(QUERY_PRESENT, key)))
        with self.assertRaises(ProofError):
            verify_batch_proof(
                dup.to_bytes(), expected_version=ledger.version, expected_root=proof.root
            )

    def test_duplicate_coord_rejected(self):
        ledger, proof = self._valid_proof()
        e0 = proof.entries[0]
        dup_entry = replace(e0)  # 完全相同的坐标与类型
        bad = replace(proof, entries=proof.entries + (dup_entry,))
        # 直接构造会被 canonical 排序；重复坐标在解码时拒绝。
        with self.assertRaises(ProofError):
            verify_batch_proof(
                bad.to_bytes(), expected_version=ledger.version, expected_root=proof.root
            )

    def test_leaf_wrong_depth_rejected(self):
        ledger, proof = self._valid_proof()
        bad_entries = tuple(
            replace(e, level=proof.depth - 1) if e.kind == KIND_LEAF else e
            for e in proof.entries
        )
        bad = replace(proof, entries=bad_entries)
        with self.assertRaises(ProofError):
            verify_batch_proof(
                bad.to_bytes(), expected_version=ledger.version, expected_root=proof.root
            )

    def test_index_out_of_bounds_rejected(self):
        ledger, proof = self._valid_proof()
        bad_entries = tuple(
            replace(e, index=1 << e.level) if e.kind == KIND_NODE else e
            for e in proof.entries
        )
        bad = replace(proof, entries=bad_entries)
        with self.assertRaises(ProofError):
            verify_batch_proof(
                bad.to_bytes(), expected_version=ledger.version, expected_root=proof.root
            )

    def test_non_canonical_order_rejected_via_raw_bytes(self):
        _, proof = self._valid_proof()
        raw = bytearray(proof.to_bytes())
        # 直接破坏 u16 深度头以外的字节不易定位；改为手工拼一份乱序证明。
        ledger = make_ledger(8)
        key = synthetic_key(11)
        ledger.put(key, b"v")
        good = build_batch_proof(
            ledger.store, ledger.version, ledger.root(), [Query(QUERY_PRESENT, key)]
        )
        head = (
            PROOF_MAGIC
            + encoding.u8(PROOF_VERSION)
            + encoding.u16(good.depth)
            + encoding.u64(good.version)
            + good.root
            + encoding.u32(len(good.queries))
        )
        for q in good.queries:
            head += encoding.u8(q.kind) + encoding.blob(q.key)
        ordered = sorted(good.entries, key=lambda e: e.sort_key())
        shuffled = list(ordered)
        shuffled[0], shuffled[-1] = shuffled[-1], shuffled[0]
        body = encoding.u32(len(shuffled))
        for e in shuffled:
            body += encoding.u16(e.level) + encoding.index_value(e.index) + encoding.u8(e.kind)
            if e.kind == KIND_LEAF:
                body += encoding.blob(e.key) + encoding.blob(e.value)
            elif e.kind == KIND_NODE:
                body += e.left + e.right
        with self.assertRaises(ProofError):
            verify_batch_proof(
                head + body, expected_version=good.version, expected_root=good.root
            )


class MaliciousProofTests(unittest.TestCase):
    def setUp(self):
        self.depth = 12
        self.ledger = make_ledger(self.depth)
        self.keys = distinct_keys(self.depth, 6)
        for i, key in enumerate(self.keys):
            self.ledger.put(key, synthetic_value(i))
        self.root = self.ledger.root()
        self.proof = build_batch_proof(
            self.ledger.store,
            self.ledger.version,
            self.root,
            [Query(QUERY_PRESENT, k) for k in self.keys[:3]]
            + [Query(QUERY_ABSENT, synthetic_key(4242))],
        )

    def _verify(self, proof: BatchProof, *, version=None, root=None):
        return verify_batch_proof(
            proof.to_bytes(),
            expected_version=self.ledger.version if version is None else version,
            expected_root=self.root if root is None else root,
        )

    def test_unrelated_entry_rejected(self):
        # 挂一个从根不可达的坐标（level=2 的最右节点，查询路径不经过它）。
        rogue = ProofEntry(2, 3, KIND_EMPTY)
        bad = replace(self.proof, entries=self.proof.entries + (rogue,))
        with self.assertRaises(ProofError):
            self._verify(bad)

    def test_contradictory_child_hash_rejected(self):
        node_entries = [e for e in self.proof.entries if e.kind == KIND_NODE]
        self.assertTrue(node_entries)
        target = node_entries[0]
        swapped = replace(target, left=target.right, right=target.left)
        bad_entries = tuple(swapped if e is target else e for e in self.proof.entries)
        bad = replace(self.proof, entries=bad_entries)
        with self.assertRaises(ProofError):
            self._verify(bad)

    def test_leaf_key_binding_enforced(self):
        leaf_entries = [e for e in self.proof.entries if e.kind == KIND_LEAF]
        self.assertTrue(leaf_entries)
        target = leaf_entries[0]
        # 用另一个键的叶子替换载荷：叶哈希改变，父子承诺断裂。
        forged = replace(target, key=synthetic_key(31337), value=b"forged")
        bad_entries = tuple(forged if e is target else e for e in self.proof.entries)
        bad = replace(self.proof, entries=bad_entries)
        with self.assertRaises(ProofError):
            self._verify(bad)

    def test_wrong_depth_rejected(self):
        bad = replace(self.proof, depth=self.depth + 1)
        with self.assertRaises(ProofError):
            self._verify(bad)

    def test_implicit_version_conversion_rejected(self):
        # 证明声明 vN，验证方只持有 vN-1/vN+1 的根：任何隐式转换都判证据不足。
        with self.assertRaises(ProofError):
            verify_batch_proof(
                self.proof.to_bytes(),
                expected_version=self.ledger.version + 1,
                expected_root=self.root,
            )
        with self.assertRaises(ProofError):
            verify_batch_proof(
                self.proof.to_bytes(),
                expected_version=self.ledger.version - 1,
                expected_root=self.root,
            )

    def test_wrong_root_rejected(self):
        wrong_root = bytes((self.root[0] ^ 0x01,)) + self.root[1:]
        with self.assertRaises(ProofError):
            verify_batch_proof(
                self.proof.to_bytes(),
                expected_version=self.ledger.version,
                expected_root=wrong_root,
            )

    def test_empty_vs_leaf_contradiction_rejected(self):
        # 找到一个 NODE，其"沿某条 PRESENT 查询路径"的孩子在证明里有实体条目；
        # 把该孩子哈希改成空承诺，制造"声明为空但坐标仍有实体条目"的矛盾。
        empty = empty_hashes(self.depth)
        present_query = next(q for q in self.proof.queries if q.kind == QUERY_PRESENT)
        path = key_path(present_query.key, self.depth)
        coord_set = {(x.level, x.index) for x in self.proof.entries}
        target = None
        forged = None
        for e in self.proof.entries:
            if e.kind != KIND_NODE:
                continue
            side = bit_at(path, e.level)
            child_coord = (e.level + 1, e.index * 2 + side)
            if child_coord not in coord_set:
                continue
            empty_hash_at_child = empty[self.depth - e.level - 1]
            target = e  # 保留原始对象身份，下面用 `x is target` 匹配
            forged = (
                replace(e, left=empty_hash_at_child)
                if side == 0
                else replace(e, right=empty_hash_at_child)
            )
            break
        self.assertIsNotNone(target, "测试前置：应找到可篡改的路径上 NODE")
        bad_entries = tuple(forged if x is target else x for x in self.proof.entries)
        bad = replace(self.proof, entries=bad_entries)
        with self.assertRaises(ProofError):
            self._verify(bad)


class HistoryAndReplayTests(unittest.TestCase):
    def test_long_history_withdraw_reregister_interleaving(self):
        depth = 24
        ledger = make_ledger(depth)
        keys = distinct_keys(depth, 8)
        # 长期交错历史：重复加入相同键、撤回、重登、根版本交错。
        schedule = [
            (EVENT_PUT, 0, b"v0-a"),
            (EVENT_PUT, 1, b"v1-a"),
            (EVENT_PUT, 0, b"v0-b"),       # 同键覆盖
            (EVENT_PUT, 2, b"v2-a"),
            (EVENT_DELETE, 1, None),
            (EVENT_PUT, 3, b"v3-a"),
            (EVENT_DELETE, 0, None),
            (EVENT_PUT, 0, b"v0-c"),       # 撤回后重登
            (EVENT_PUT, 4, b""),           # 空值登记
            (EVENT_PUT, 1, b"v1-b"),       # 撤回键重登
            (EVENT_PUT, 2, b"v2-b"),
            (EVENT_DELETE, 4, None),
            (EVENT_PUT, 4, b"v4-b"),
            (EVENT_PUT, 0, b"v0-c"),       # 同值重复写入（不产生新版本）
        ]
        versions_before = ledger.version
        for op, i, value in schedule:
            if op == EVENT_PUT:
                ledger.put(keys[i], value)
            else:
                ledger.delete(keys[i])

        # 在每个历史版本上对随机键生成并验证证明，旧根必须始终可用。
        absent_key = synthetic_key(777)
        for version in range(versions_before, ledger.version + 1):
            root = ledger.root(version)
            queries = [Query(QUERY_PRESENT, k) for k in keys[:4]]
            queries.append(Query(QUERY_ABSENT, absent_key))
            # 只对该版本真实存在的键断言 PRESENT，其余改 ABSENT。
            corrected = []
            for q in queries:
                status, _ = ledger.store.get(root, q.key)
                want = QUERY_PRESENT if status == PRESENT else QUERY_ABSENT
                corrected.append(Query(want, q.key))
            proof = build_batch_proof(ledger.store, version, root, corrected)
            ok, results = verify_batch_proof(
                proof.to_bytes(), expected_version=version, expected_root=root
            )
            self.assertTrue(ok)
            for q in corrected:
                status, value = ledger.store.get(root, q.key)
                expected_status = QUERY_PRESENT if status == PRESENT else QUERY_ABSENT
                self.assertEqual(results[q.key][0], expected_status)
                if status == PRESENT:
                    self.assertEqual(results[q.key][1], value)

    def test_event_log_replay_reproduces_every_root(self):
        depth = 16
        ledger = make_ledger(depth)
        keys = distinct_keys(depth, 10)
        ledger.put(keys[0], b"a")
        ledger.put(keys[1], b"b")
        ledger.put(keys[0], b"a2")
        ledger.delete(keys[1])
        ledger.put(keys[2], b"")
        ledger.put(keys[1], b"b2")
        ledger.put(keys[0], b"a2")  # 同值写入

        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "events.log")
            ledger.write_log(path)
            replayed = Ledger.replay_log_file(path, depth=depth)

        self.assertTrue(ledger.diff_roots(replayed))
        self.assertEqual(ledger.roots(), replayed.roots())
        # 事件序号连续且可逐条解析。
        parsed = [LedgerEvent.from_logline(e.to_logline()) for e in ledger.events]
        self.assertEqual([e.seq for e in parsed], list(range(len(parsed))))

    def test_replay_rejects_non_contiguous_seq(self):
        events = [
            LedgerEvent(0, EVENT_PUT, synthetic_key(0), b"x"),
            LedgerEvent(2, EVENT_PUT, synthetic_key(1), b"y"),  # 跳号
        ]
        with self.assertRaises(ValueError):
            Ledger.replay(events, depth=8)

    def test_old_roots_remain_verifiable_after_many_generations(self):
        depth = 20
        ledger = make_ledger(depth)
        anchor_key = synthetic_key(5)
        ledger.put(anchor_key, b"anchor")
        anchor_version = ledger.version
        anchor_root = ledger.root(anchor_version)

        # 之后大量改动，锚点键被覆盖、撤回、重登多次。
        for i in range(30):
            ledger.put(synthetic_key(100 + i), bytes([i]))
        ledger.delete(anchor_key)
        ledger.put(anchor_key, b"anchor-2")

        proof = build_batch_proof(
            ledger.store,
            anchor_version,
            anchor_root,
            [Query(QUERY_PRESENT, anchor_key)],
        )
        ok, results = verify_batch_proof(
            proof.to_bytes(), expected_version=anchor_version, expected_root=anchor_root
        )
        self.assertTrue(ok)
        self.assertEqual(results[anchor_key], (QUERY_PRESENT, b"anchor"))


class BoundaryAndRandomizedTests(unittest.TestCase):
    def test_empty_tree_version_zero_absent_proof(self):
        depth = 16
        ledger = make_ledger(depth)
        self.assertEqual(ledger.version, 0)
        root = ledger.root(0)
        key = synthetic_key(0)
        proof = build_batch_proof(
            ledger.store, 0, root, [Query(QUERY_ABSENT, key)]
        )
        # 空树证明只含一个根层 EMPTY 条目。
        self.assertEqual(len(proof.entries), 1)
        self.assertEqual(proof.entries[0], ProofEntry(0, 0, KIND_EMPTY))
        ok, results = verify_batch_proof(
            proof.to_bytes(), expected_version=0, expected_root=root
        )
        self.assertTrue(ok)
        self.assertEqual(results[key], (QUERY_ABSENT, None))

    def test_conflicting_assertion_same_key_rejected(self):
        ledger = make_ledger(8)
        key = synthetic_key(0)
        ledger.put(key, b"v")
        with self.assertRaises(ValueError):
            build_batch_proof(
                ledger.store,
                ledger.version,
                ledger.root(),
                [Query(QUERY_PRESENT, key), Query(QUERY_ABSENT, key)],
            )

    def test_randomized_all_keys_proofs_always_verify(self):
        import random

        rng = random.Random(20261129)
        depth = 10
        ledger = make_ledger(depth)
        keys = distinct_keys(depth, 30)
        live: set[bytes] = set()
        for step in range(200):
            key = rng.choice(keys)
            if rng.random() < 0.65:
                value = b"" if rng.random() < 0.2 else synthetic_value(rng.randrange(10_000))
                ledger.put(key, value)
                live.add(key)
            elif key in live:
                ledger.delete(key)
                live.discard(key)
            root = ledger.root()
            sample = rng.sample(keys, rng.randint(1, 8))
            queries = []
            for k in sample:
                want = QUERY_PRESENT if k in live else QUERY_ABSENT
                queries.append(Query(want, k))
            # 去重后再出证。
            uniq = {q.key: q for q in queries}
            proof = build_batch_proof(
                ledger.store, ledger.version, root, list(uniq.values())
            )
            ok, results = verify_batch_proof(
                proof.to_bytes(), expected_version=ledger.version, expected_root=root
            )
            self.assertTrue(ok)
            for q in uniq.values():
                status, value = ledger.get(q.key)
                expect = QUERY_PRESENT if status == PRESENT else QUERY_ABSENT
                self.assertEqual(results[q.key][0], expect)
                if expect == QUERY_PRESENT:
                    self.assertEqual(results[q.key][1], value)


class UpdateCostTests(unittest.TestCase):
    def test_single_key_update_touches_only_path(self):
        depth = 256
        store = NodeStore(depth)
        root = store.empty_root
        keys = distinct_keys(depth, 200)

        for i, key in enumerate(keys):
            root = store.put(root, key, synthetic_value(i))
            # 访问节点数被深度钳制，与已登记键总数无关。
            self.assertLessEqual(store.last_update_accesses, depth + 1)
            self.assertLessEqual(store.last_update_created, depth + 1)

        # 100 键与 200 键的树上做单键更新，访问量都在 O(D) 且量级相同。
        small = NodeStore(depth)
        r_small = small.empty_root
        for i in range(100):
            r_small = small.put(r_small, synthetic_key(10_000 + i), b"x")
        r_small = small.put(r_small, synthetic_key(10_000), b"updated")
        access_small = small.last_update_accesses

        big = NodeStore(depth)
        r_big = big.empty_root
        for i in range(2000):
            r_big = big.put(r_big, synthetic_key(20_000 + i), b"x")
        r_big = big.put(r_big, synthetic_key(20_000), b"updated")
        access_big = big.last_update_accesses

        self.assertLessEqual(access_big, depth + 1)
        self.assertLessEqual(abs(access_big - access_small), 2)

    def test_record_store_shares_unchanged_subtrees_across_generations(self):
        depth = 32
        store = NodeStore(depth)
        root = store.empty_root
        keys = distinct_keys(depth, 50)
        roots = []
        for i, key in enumerate(keys):
            root = store.put(root, key, synthetic_value(i))
            roots.append(root)
        # 每代新增节点不超过 depth+1；总记录数远小于"代数 × 全树节点"。
        self.assertLessEqual(store.record_count, len(keys) * (depth + 1))
        # 所有历史根仍可在同一存储上读取。
        for i, key in enumerate(keys):
            status, value = store.get(roots[i], key)
            self.assertEqual(status, PRESENT)
            self.assertEqual(value, synthetic_value(i))

    def test_content_addressing_reuses_identical_leaf(self):
        store = NodeStore(16)
        root = store.empty_root
        key = synthetic_key(3)
        root = store.put(root, key, b"same")
        count_after_first = store.record_count
        # 撤回后用相同值重登：叶子记录按内容哈希复用。
        root = store.delete(root, key)
        root = store.put(root, key, b"same")
        leaf_h = hash_leaf(key, b"same")
        self.assertIn(leaf_h, store._records)
        self.assertEqual(store.record_count, count_after_first)


class BitOrderTests(unittest.TestCase):
    def test_msb_first_path_and_index_consistency(self):
        depth = 24
        key = synthetic_key(42)
        path = key_path(key, depth)
        # 手工按 MSB 位走一遍序号，与 _path_index_at 的整数移位结果一致。
        from smt.proof import _path_index_at

        walked = 0
        for level in range(depth):
            walked = (walked << 1) | bit_at(path, level)
            self.assertEqual(walked, _path_index_at(path, level + 1))
        self.assertEqual(_path_index_at(path, 0), 0)
        # 叶槽序号 = 路径摘要的最高 depth 位（MSB-first）。
        self.assertEqual(
            _path_index_at(path, depth),
            int.from_bytes(path, "big") >> (256 - depth),
        )

    def test_sibling_direction_changes_leaf_index_by_one(self):
        depth = 10
        ledger = make_ledger(depth)
        (_, ka), (_, kb) = find_two_keys_shared_prefix(depth, shared=depth - 1)
        ledger.put(ka, b"a")
        ledger.put(kb, b"b")
        ia = int.from_bytes(key_path(ka, depth), "big") >> (256 - depth)
        ib = int.from_bytes(key_path(kb, depth), "big") >> (256 - depth)
        self.assertEqual(ia ^ ib, 1, "仅末位不同的两键应落在相邻叶槽")
        proof = build_batch_proof(
            ledger.store,
            ledger.version,
            ledger.root(),
            [Query(QUERY_PRESENT, ka), Query(QUERY_PRESENT, kb)],
        )
        ok, _ = verify_batch_proof(
            proof.to_bytes(), expected_version=ledger.version, expected_root=ledger.root()
        )
        self.assertTrue(ok)


if __name__ == "__main__":
    unittest.main()
