"""稀疏 Merkle 树（SMT）——固定深度、持久化内容寻址、批量存在性证明。

仅依赖 Python 3.12 标准库。所有输入均为合成键值，见 :mod:`smt.synthetic`。

模块划分：

* :mod:`smt.hashutil`  —— 哈希原语、节点类型的域隔离、空子树哈希、位序；
* :mod:`smt.encoding`  —— 证明的唯一（canonical）二进制编解码；
* :mod:`smt.store`     —— 内容寻址节点存储与单键 O(D) 读写；
* :mod:`smt.ledger`    —— 版本化账本（根版本、撤回/重登、事件日志可复算）；
* :mod:`smt.proof`     —— 批量剪枝证明的生成与独立验证器；
* :mod:`smt.reference` —— 小深度完全树参考实现（朴素真值）；
* :mod:`smt.synthetic` —— 确定性合成键值生成。
"""

from .hashutil import (
    DEFAULT_DEPTH,
    HASH_SIZE,
    bit_at,
    common_prefix_len,
    empty_hash,
    hash_leaf,
    hash_internal,
)
from .store import NodeStore, MISSING, PRESENT
from .ledger import Ledger, LedgerEvent
from .proof import (
    Query,
    BatchProof,
    ProofEntry,
    KIND_EMPTY,
    KIND_LEAF,
    KIND_NODE,
    PROOF_MAGIC,
    PROOF_VERSION,
)
from .reference import ReferenceSMT

__all__ = [
    "DEFAULT_DEPTH",
    "HASH_SIZE",
    "bit_at",
    "common_prefix_len",
    "empty_hash",
    "hash_leaf",
    "hash_internal",
    "NodeStore",
    "MISSING",
    "PRESENT",
    "Ledger",
    "LedgerEvent",
    "Query",
    "BatchProof",
    "ProofEntry",
    "KIND_EMPTY",
    "KIND_LEAF",
    "KIND_NODE",
    "PROOF_MAGIC",
    "PROOF_VERSION",
    "ReferenceSMT",
]
