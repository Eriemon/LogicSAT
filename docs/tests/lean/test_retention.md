# 可提取的决策前缀与 RUP 传播候选

本轮回跳和重启的新增结论见 [回退闭包](test_rollback.md)、[完整回跳候选](test_rewind.md)和 [RUP 公式替换](test_restart.md)。下文描述先前对应提取物，不将后续候选等同于默认程序。

[证明](../../../tests/lean/test_retention.lean)仅适用于 `results/solver-verification/repair/retention/candidate.patch` 对应的候选。正式版的 `Logicsat.lean` 没有以下两个新入口。不能把候选定理计入正式版的证明数。

`rust/src/sat.rs` 中的 `retained_level` 将原内联循环拆为按位置读取假设、赋值、原因和层号的扫描。`request` 按实际无符号绝对值下标构造逻辑请求。`within` 要求下标在三张表中有效。`retained_exact` 以剩余假设数为终止量，保持未扫描后缀从当前层继续的结果等于整个列表的结果。它直接证明生产提取的循环等价于先前的短路参考扫描，保留的每个新层都是按顺序请求的决策。重复假设不建立额外层。

`rust/src/rup.rs` 将传播分成 `propagate_binary` 和 `propagate_watched`，保持二元优先、已满足阻塞文字的跳过、迁移后重读原槽以及冲突时的提前退出。`Checked` 逐次记录 `force` 的真实后状态，`stopping` 区分扫描结束和碰到已赋反值的下标。`rup_binary` 在初始桶范围、键编码的两个索引和最坏追加空间有界时证明整个二元扫描。长桶和外层队列已经提取，未一并证明。完整 `restart` 仍有借用投影和标准库调用的翻译问题。

在 `retention/verified` 使用同一 Aeneas 环境和 `141e508e` 开头的生成源码。`sat-entry.txt` 和 `rup-entry.txt` 记录用于界定提取范围的转调。按 [test_analysis](test_analysis.md) 编译该候选的前置模块，再运行 `lean -j2 -DwarningAsError=true --root=../tests/lean -o test_retention.olean ../tests/lean/test_retention.lean`。记录见 `verified/retention.log`。
