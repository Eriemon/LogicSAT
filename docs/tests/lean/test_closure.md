# 可达状态、紧凑子句和增量查询

[Lean 脚本](../../../tests/lean/test_closure.lean)导入 `test_rollback`，在 server_6 的 `results/solver-verification/repair/symmetric/verified` 使用 Lean 4.38.0-rc2 与既有 Aeneas 库。执行 `lean -j2 -DwarningAsError=true --root=../tests/lean -o test_closure.olean ../tests/lean/test_closure.lean`。七条定理的公理依赖在 `closure.log`。本轮 Charon 和 Aeneas 从当前工程重新提取相同入口，检查生成模块与原有依赖逐字节一致。

## 从物理存储到执行状态

`append_layout` 把末哨兵和数据数组末尾对应起来。对新行，切片从旧长度开始，恰好取回整行。对旧行，其两个偏移均在追加前的范围内，取出的内容不变。`publish` 将该结论用于 `Steps.learn`，调用者不必再直接给出新库的 `aligned` 结论。调用者仍须证明真实追加的两次写入、结束偏移和已核验的学习证书。

`queue_ready` 从可达性和队列非空推出当前读取确有非零赋值、层级和原因索引有效。用 Aeneas 的机器字加法验证消费指针递增，并重建 `Steps.consume`。它不把队首的存在当作监视列表处理成功。`reachable_models` 将同一条轨迹的数据库模型不变性、深度、空槽和对决策相容的赋值约束合并起来。轨迹关系仍包含单位前提、有效学习证书和若干真实执行结果。尚未从整个 `drive` 无条件导出这些条件。

## 从有限枚举到任意赋值

`encode` 按低位优先编码任意布尔函数，`bit_at` 以位数归纳证明每个有效位都可恢复。`assignment` 按变量编号构造带符号文字表。`solutions` 与原验收驱动使用相同的过滤枚举。`exhaustive` 证明该表恰好覆盖满足所有行的赋值，`answer_total` 将通过验收的答案连接到有模型或不存在满足假设的赋值。数学结论对任意位数成立，运行驱动仍使用八个变量。该证明不表示生产求解器必然通过独立验收。
