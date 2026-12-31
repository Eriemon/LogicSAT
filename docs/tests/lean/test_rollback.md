# 生产回退与轨迹截断

[证明源文件](../../../tests/lean/test_rollback.lean)直接使用 [增量堆关系](test_incremental.md)和 Rust 经 Aeneas 提取的 `sat.Search.rollback`。正式工作目录是 `results/solver-verification/repair/safety/verified`，模块依赖 `test_incremental.olean`。运行 `lean -j2 -DwarningAsError=true --root=../tests/lean -o test_rollback.olean ../tests/lean/test_rollback.lean`。`rollback.log` 记录 12 条定理的依赖。

## 单步撤销

证书栈把最新赋值放在表头，物理轨迹按时间正序存储。`last_physical` 通过 `mirror` 的末项取回变量下标、真实层号和有效值槽。`layer_step` 从 `Execution` 的前缀历史推出相邻层号只能相同或相差一层。`packed` 将列表转换成有长度索引的 Aeneas 列表。`packed_val`、`clip` 和 `clip_val` 证明截断后恰好保留前 $n$ 个元素。无越界索引被解释为有效文字。

`Core` 保留生产堆和全部槽的对应关系。回退中间态的决策层尚未更新，`peel` 只模拟清空一个值槽、取较短轨迹和临时重置消费游标。`peel_core` 用旧轨迹无重复性证明清掉的下标不会出现在保留前缀内，剩余每个物理值仍能找到对应的证书条目。失效槽中的原因和层号可以保留原值。读取原因必须先证明赋值仍在有效轨迹内。

## 完整后缀

`undo_take` 证明读取位置不超过保留长度时，完整旧日志和短日志给出相同回退结果。`undo_le` 证明结果游标不超过输入长度。`finish_core` 把临时态和真实结束时的消费位置、目标层接合。`recover` 对逆序证书栈归纳，依次应用 `peel_core`，不假定撤销之后的 `Stable`。`shortened_exact` 证明最终保留所有且仅保留层号不超过目标的赋值，顺序不变。

`rollback_stable` 使用真实 `rollback` 的成功后置条件和 `commit` 的列表截断语义建立 `Stable`，消费位置等于最终轨迹长度。正式版 `Vec::truncate` 的库实现未由 Aeneas 直接翻译。[独立的回退候选](test_rewind.md)改用可翻译的 `resize`，直接覆盖完整调用。

## 闭包范围

`Steps` 的初始化、写入、决策、回退、消费及学习构成归纳关系。`closure` 对其中全部有限路径证明存在配对的证书赋值表。`consume` 只断言消费位置在原游标与队尾之间，不能推出真实传播没有漏掉单位或冲突。`force` 依赖实际单位条件，`learn` 依赖新布局对齐与独立证书通过。还需要从监视桶的实际操作、学习、初始化和调度证明每个真实堆转换都属于该关系。
