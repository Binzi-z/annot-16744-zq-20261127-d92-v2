# 设计说明：固定深度稀疏 Merkle 证物索引

仅用 Python 3.12 标准库；所有键值为确定性合成数据（`smt/synthetic.py`）。
本文把题面每一条硬要求对应到具体模块与机制。

## 1. 节点类型的域隔离

`smt/hashutil.py` 用三个互不重叠的单字节域标签进入 SHA256：

| 节点类型 | 承诺公式 | 域标签 |
| --- | --- | --- |
| 空槽/空子树 | `SHA256(0x00 ‖ u32be(h))`（仅 h=0 直用；上层递归） | `0x00` |
| 登记叶子 | `SHA256(0x01 ‖ u32be(|k|) ‖ k ‖ L(v))` | `0x01` |
| 内部节点 | `SHA256(0x02 ‖ left ‖ right)` | `0x02` |

长度全部显式编码（定宽或长度前缀），叶子值再用一个存在位区分空值
（`L(b"")=0x00`，`L(v)=0x01‖u32be(n)‖v`）。因此不存在跨类型的拼接歧义，
也无法把内部节点输入伪装成叶子。`test_domain_separation_no_cross_type_collision`
断言三类承诺集合两两不相交。

## 2. 空子树（不入库的隐式承诺）

`empty_hashes(depth)` 预计算 `empty_hash(0..depth)`：

- `empty_hash(0) = SHA256(0x00 ‖ u32be(0))` 是"未登记槽"的承诺；
- `empty_hash(h+1) = H_internal(empty_hash(h), empty_hash(h))`。

整棵空树在深度 D 的根完全确定、零存储。写时复制中，两个孩子都空的节点
直接塌缩回隐式空承诺（`store.py` 的 `new_left/new_right` 双空判断），
所以稀疏实现只实体化"非空"节点。

## 3. 叶键绑定

叶子承诺同时绑定键与值：`H_leaf(key, value)`。验证器对每个 LEAF 条目做两层检查
（`proof.py` 第一、三遍）：

1. 条目标称的叶槽序号必须等于 `key_path(leaf.key)` 的高 D 位，防止把叶子放错槽；
2. 第三遍沿查询路径到达叶槽时，`entry.key` 必须逐字节等于查询键。

`test_leaf_key_binding_enforced` 用另一个键替换叶子载荷，承诺链立即断裂被拒。

## 4. 位序（MSB-first）

键经 `key_path = SHA256("smt-path:v1" ‖ len ‖ key)` 得 256 位摘要，从**最高有效位**
起依次作为第 0..D-1 层方向位，0 走左、1 走右。层 `level` 的节点序号 = 路径前
`level` 个 MSB 位拼成的整数（`proof._path_index_at`）。参考树、存储、证明、验证器
共用同一约定；`test_msb_first_path_and_index_consistency` 手工移位核对，
`test_sibling_direction_changes_leaf_index_by_one` 验证仅末位不同的两键落入相邻槽。

## 5. 证明的唯一（canonical）编码

`smt/encoding.py` + `BatchProof.to_bytes/from_bytes`：

- 魔数 `SMTBPROF` + 格式版本 + `u16` 深度 + `u64` 版本 + 32B 根；
- 整数定宽大端；变长字节串 `u32be` 长度前缀；
- 节点序号支持 256 位：`u16` 长度前缀 + 最短大端（0 编码为零长度），每个非负整数唯一表示；
- 查询按 `(kind,key)`、条目按 `(level,index,kind)` 排序后写入；
- 解码强制顺序、拒绝重复查询/重复坐标/尾部多余字节/截断。

同证明恒等字节：`from_bytes(to_bytes(p)).to_bytes() == to_bytes(p)`，
生成器在 `build_batch_proof` 末尾自检该往返。

## 6. 批量证明只带必要共享旁支

`build_batch_proof` 让每个查询沿自己的根→叶路径收集坐标，共前缀坐标在字典里
按 `(level,index)` 自然合并，**共享旁支只编码一次**；进入隐式空子树即停，
不再发更深的冗余 EMPTY 条目。`test_common_prefix_shares_siblings` 断言合并证明
严格小于两份单独证明之和；规模报告的受控共前缀实验实测约 17.5% 条目节省。

## 7. 独立验证器的拒绝清单（`verify_batch_proof`）

验证器只吃证明字节 + 显式可信 `(version, root)`，完全不接触节点存储。拒绝项：

| 攻击/缺陷 | 触发检查 | 测试 |
| --- | --- | --- |
| 重复查询 / 同键冲突断言 | 解码期 `seen_q` / `seen_keys` | `test_duplicate_query_rejected`、`test_conflicting_assertion_same_key_rejected` |
| 重复坐标条目 | 解码期 `seen_coord` | `test_duplicate_coord_rejected` |
| 无关节点（不在任何查询路径） | 第二遍 `all_path_coords` 相关性 | `test_unrelated_entry_rejected` |
| 父子承诺矛盾 | 第二遍路径上孩子承诺比对 | `test_contradictory_child_hash_rejected` |
| 空/实体同坐标矛盾 | 第二遍空承诺分支 | `test_empty_vs_leaf_contradiction_rejected` |
| 放错深度（LEAF 不在叶层、NODE 在叶层、level>depth、index 越界） | 解码 + 第一遍 | `test_leaf_wrong_depth_rejected`、`test_index_out_of_bounds_rejected` |
| 叶键绑定破坏 | 第一遍路径序号 + 第三遍键比对 | `test_leaf_key_binding_enforced` |
| 非 canonical 乱序/截断/尾随/魔数版本错 | 解码期 | `CanonicalEncodingTests` |
| 根不匹配 / 深度不匹配 | 根重算与头部核对 | `test_wrong_root_rejected`、`test_wrong_depth_rejected` |
| 隐式版本转换 | 版本必须逐字等于显式期望值 | `test_implicit_version_conversion_rejected` |

## 8. 键缺失 vs 值为空

- 缺失：槽位承诺 `== empty_hash(0)`，无叶子记录；
- 空值：登记了真叶子 `H_leaf(key, b"")`，承诺与空槽不同。

`store.get` 返回 `(MISSING, None)` 或 `(PRESENT, value)`，`value` 允许 `b""`。
验证器对 ABSENT 查询只要叶槽存在叶子（哪怕值为空）即拒绝；对 PRESENT 查询
遇到空槽即拒绝。见 `MissingVsEmptyTests` 全部用例。

## 9. 多历史根、撤回/重登、可复算语义

- 版本号单调，版本 0 为空树；每次 `put/delete` 产生新版本并保留旧根（`ledger.py`）。
- 撤回使槽位回到隐式空承诺；重登按内容哈希复用叶子（`test_content_addressing_reuses_identical_leaf`）。
- 所有写操作进只追加事件日志（canonical JSON 行，含连续 `seq`）。
  `Ledger.replay` 从零重放，`seq` 跳号即拒；验收口径是**逐字节复现每代根**
  （`test_event_log_replay_reproduces_every_root`、`test_replay_rejects_non_contiguous_seq`）。
- 旧根在任意后续代数后仍可出证并通过验证（`test_old_roots_remain_verifiable_after_many_generations`）。

## 10. 禁止隐式版本转换

`build_batch_proof(..., version, root, ...)` 与 `verify_batch_proof(..., expected_version=, expected_root=)`
都把版本/根设为必传显式参数；证明头部的版本、根与验证方持有值任一不符即
`ProofError`。系统没有"取最新根"的验证路径——`Ledger.root(None)` 仅用于账本
内部便利，绝不进入证明验证。

## 11. 单键更新不遍历整树

`NodeStore._mutate` 沿单条路径递归写时复制，只访问/新建该路径上的节点，
访问量被 `D+1` 钳制，与现存键数 N 无关（`UpdateCostTests` + 规模报告第 2 节）。
稠密完全树节点数 `2^(D+1)-1` 在 D=256 下不可行，本实现单键更新恒为 O(D)。

## 模块布局

```
smt/
  hashutil.py   域隔离哈希、空树表、MSB-first 路径
  encoding.py   canonical 字节编解码（含 256 位序号）
  store.py      内容寻址存储、O(D) 读写、写时复制
  ledger.py     版本账本、事件日志、重放复算
  proof.py      批量证明生成 + 独立验证器
  reference.py  小深度朴素完全树（差分真值）
  synthetic.py  确定性合成键值
tests/test_smt.py   39 个测试
tools/scale_eval.py 规模评估，产出 scale_metrics.json 与 docs/scale_report.md
```
