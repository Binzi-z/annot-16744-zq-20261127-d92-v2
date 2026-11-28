# 稀疏证物集合的批量存在性校验

固定深度稀疏 Merkle 树（SMT）的离线证物索引：批量证明一批摘要**已登记**、
另一些在指定版本**确实未登记**。纯 Python 3.12 标准库，仅用合成键值。

题面见 `task/PROMPT.txt`；设计决策与题面逐条对应见 [`DESIGN.md`](DESIGN.md)；
规模实测见 [`docs/scale_report.md`](docs/scale_report.md)。

## 运行

```powershell
# 测试（39 个，含朴素完全树差分、恶意证明拒绝、历史重放）
python -m unittest discover -s tests -v

# 端到端演示：登记/空值/撤回/重登/批查/历史版本/隐式转换拒绝/日志重放
python tools/demo.py

# 规模评估：查询数、旁支数、更新访问节点、多代快照内存
python tools/scale_eval.py   # 产出 scale_metrics.json 与 docs/scale_report.md
```

## 关键语义

- **域隔离**：空/叶/内部节点用不同域标签进 SHA256，长度全部显式编码。
- **空子树**：`empty_hash(h)` 确定性推出、不入库；双空节点自动塌缩。
- **叶键绑定 + MSB-first 位序**：叶子同时绑定键值，路径取摘要最高位。
- **缺失 ≠ 空值**：缺失是空槽承诺；空值是真叶子 `H_leaf(k, b"")`。
- **canonical 唯一编码**：定宽前缀 + 强制排序，乱序/重复/截断/尾随一律拒绝。
- **共享旁支**：共前缀坐标在批量证明中只编码一次。
- **独立验证器**：只信显式 `(version, root)`，拒绝重复/无关/矛盾/错深度节点，
  任何隐式版本转换都判证据不足。
- **可复算历史**：事件日志重放须逐字节复现每代根；旧根在任意后代仍可验证。
- **O(D) 更新**：单键插入/覆盖/撤回只走一条路径，不遍历整棵树。

## 布局

```
smt/          核心库（hashutil/encoding/store/ledger/proof/reference/synthetic）
tests/        单元与差分测试
tools/        demo.py 端到端演示；scale_eval.py 规模评估
docs/         规模评估报告
DESIGN.md     设计与题面要求对照
```
