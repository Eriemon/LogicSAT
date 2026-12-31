# 增量请求前缀与 RUP 空行检查

[实现](../../../tests/lean/test_query_chain.lean)依赖 `test_rewind`、`test_closure` 和 `test_reload`。在 `results/solver-verification/repair/rewind/verified` 使用 Lean 4.38.0-rc2 运行 `lean -j2 -DwarningAsError=true --root=../tests/lean -o test_query_chain.olean ../tests/lean/test_query_chain.lean`。九条定理记录在 `query_chain.log`，适用提取模块为 `9c608272`。这是可翻译的重构候选。

`rewind_steps` 保留生产回滚方程，证明实际截断与证书模型中的 `commit` 一致，因果表未变，深度设置为目标且队列没有待处理文字。`Legal` 对请求逐字检查非零与数组界。`reuse_steps` 将保留层数扫描、是否回退、短化后的轨迹及原请求的覆盖关系放在同一个结论中。没有发生回退时，不额外假设队列已空。`prefixes` 和 `prefixes_safe` 对任意有限个连续的请求前缀处理操作归纳。初始容量足以保证所有后续请求仍可读取，输出继续满足 `Steps` 和 `Stable`。这里的请求是保留层级的运算，还没有包含随后每次 `drive` 的传播、学习和答案返回。

`drained` 展开真实 RUP 传播循环在无待处理文字时的行为。`negate_none` 证明否定空行不会压入文字。`no_cleanup` 和 `restore` 验证清理循环不写入、原长调整不改动轨迹。`empty_open` 把这些真实调用接到未关闭状态的空行查询，证明不会错误接受矛盾。`empty_verdict` 合并已关闭分支，在队列排空时空行的 `step` 精确返回原 `closed` 位，整个状态不变。没有把排空条件延伸到有未传播单位文字的状态。
