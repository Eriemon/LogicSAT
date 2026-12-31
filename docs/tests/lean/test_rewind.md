# 可直接提取的生产回跳

[Lean 文件](../../../tests/lean/test_rewind.lean)验证 `rewind/candidate.patch`。使用 `results/solver-verification/repair/rewind/verified` 及其中的 `9c608272` 提取物，先编译 [rollback](test_rollback.md) 与 [retention](test_retention.md)，再执行 `lean -j2 -DwarningAsError=true --root=../tests/lean -o test_rewind.olean ../tests/lean/test_rewind.lean`。`rewind.log` 记录三条定理。

候选将 `rust/src/sat.rs` 的 `self.log.truncate(end)` 改为 `self.log.resize(end, 0)`。`rewind_exact` 利用真实 `rollback` 的返回值和 `undo_le` 证明目标长度不超过原长度，所以新增元素路径不可达。用标准库绑定 `Vec.resize_spec` 和向量外延性连接 `clip`，从而直接证明完整 `sat.Search.rewind` 成功保持 `Stable`，深度是目标层，消费位置在新队尾。

`live_level` 从一个非零的当前物理赋值，反查轨迹和证书层号，证明该变量层号不会大于堆深度。`reuse` 对应先扫描请求再按需回退的组合。`reuse_exact` 由合法假设的范围推出 `within`，从连续前缀覆盖和 `live_level` 推出保留层不高于当前层。需要回退时调用 `rewind_exact`，不需要回退时保留原堆。后者没有额外断言队列已经耗尽。这里没有覆盖整个 `ask_before` 的投影构造、截止时间和搜索返回。
