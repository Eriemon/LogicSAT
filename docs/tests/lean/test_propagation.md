# 长子句、冲突支点与实际分数回放

[Lean 源码](../../../tests/lean/test_propagation.lean) 导入 [test_search_chain](test_search_chain.md)。实际调用入口来自 Charon 和 Aeneas 对最终 Rust 源码的提取。`spec_bind` 顺序组合成功条件和后置条件。没有把失败、发散或下标越界视作成功。下文区分生成代码上的定理、独立数学模型与有限执行检查。

## 长子句的局部语义

1. `swap_exact` 由标准库切片交换规则逐下标推出列表交换和排列相等。重复文字也保留。`variableOf` 计算赋值槽。`ValidLiteral` 限制下标合法、文字不为零且可安全取负。`Orient` 明确记录触发文字进入第二槽的排列，`orient_exact` 分别验证两种原位置。
2. `Exhausted` 表示下标 2 及以后均已假。`Outcome` 规定四种返回的保留项、数组变化及赋值条件。`inspect_exact` 直接调用 `sat.inspect_watch`，连接此前对 `sat.replacement` 的首个可用槽定理。前提包括至少两个文字、触发文字位于前两槽且所有文字合法。返回 `Move` 时要求新文字确实写在第二槽，记录被换出的原位置，不能只证明有某个候选。
3. `trueAt`、`extendsValues` 与 `satisfies` 用布尔模型解释有符号文字、部分赋值和子句。`false_excludes` 证明相反赋值排除真文字。`exhausted_meaning` 额外要求触发文字已假，相关变量的值为零、本文字或反文字。在每个扩展模型中，交换前后满足性一致。单位分支的子句等价于保留文字，冲突分支不可能满足，已满足分支必真。这些前提用于语义推论，前述物理后状态定理未要求输入赋值已满足子句。
4. `move_not_trigger` 证明候选文字既未假也不等于触发的假文字。`blocker_exact` 直接对生成的长桶循环体证明阻塞文字命中时搜索结构不变、游标前进一步。`queue_empty` 直接证明队列已消费完毕时返回无冲突且状态不变。尚需把非空队列的逐步调用、桶与子句的双向对应、缓存项有效性和迁移后的后继状态组成全程不变量。

## 第一唯一蕴含点

`live` 枚举从当前决策层起点到游标之前仍有标记的轨迹位置。`live_iff` 将成员关系还原成区间和标记条件。`pop_latest` 从计数与集合长度相等且大于零推出有可选支点，调用 `pivot_latest` 并验证实际清位和定宽减法。返回计数为零当且仅当弹出前该列表只含选中的一个位置。

`pop_preserves_count` 再利用轨迹不重复性，排除清位同时消去更早变量的可能。通过删除当前位置后的列表排列，证明缩短游标范围内的标记数确实等于新计数。`pop_pivot` 已连接生产 `analyze`。对每次进入 `add_reason` 的实际原因顺序、同层边界和整个归结链保持计数的证明仍待完成。

## 分支快照

`fullCase` 在任意信号类型上选取第一个命中分支的完整状态，`compactCase` 只记录指定目标。`destination_exact` 证明该目标两种求值相等。`case_environment` 对任意信号地址证明，当所有分支与后备状态只改动同一目标时，其余地址可直接读取原状态。该模型针对二态首个匹配规则。尚未直接提取 Rattle 的语法预检器、符号图合并与非阻塞赋值实现。它们另由产品测试和回退路径检查。

## 二进制浮点

`Nearest n d q` 以距离不超过半步和中点取偶数表达最近舍入。`cannot_round_up_twice` 证明两个不同的整数不可能同时满足该规格。相邻整数若同距，则其奇偶性相反。`nearest_iff` 结合原有距离定理证明正步长下该规格与可执行商余数算法等价。

`Rounded` 用精确整数分子、二的幂次分母、53 位精度对应的间距以及溢出哨兵定义结果。`rounded_iff` 与原先的 `roundUnits` 连接。`units` 以 $2^{-1074}$ 为单位解码二进制位模式。`finite_units` 限制非负有限输入，证明解码结果低于正无穷哨兵。`add_units`、`shrink_units` 和 `grow_units` 分别给出加法、缩小和增长操作的规格等式。增长和缩放常量沿用此前二进制双精度的精确分数。

`scoreMatch` 核对 `ADD`、`INSERT`、`SCALE`、`GROW` 和 `BUMP` 五类记录。`add_match`、`insert_match`、`scale_match`、`growth_match` 与 `bump_match` 说明每一类检查通过的含义。`replay` 从每份日志解码数值并拒绝非有限或负数、未知事件、算术不一致及缺失的必要记录。`main` 遍历指定的非空文件列表。独立切面、槽号、顺序和完整性检查由 [Python 探针](../benchmark/test_refinement.md)承担。

本文件证明指定舍入网格与整数求值的关系。实际数值来自诊断副本，并通过对具体位模式的回放检查。硬件指令的全域语义、所有浮点状态都处于该域、实际编译产物的精化及完整 CDCL 仍需独立证明。

## 复核

在 server_6 的 `results/solver-verification/repair/decision/refinement/translation/chain/spans/propagation/integrated/verified` 中，沿用 [前置提取步骤](test_search_chain.md)，增加 `crate::sat::inspect_watch` 和 `crate::sat::pop_pivot` 两个入口。四个转调的唯一作用是让固有方法可达。检查生产源文件与提取副本的前缀和其余文件一致。复用隔离环境的 Lean 4.38.0-rc2 及 Aeneas 路径，在五个前置模块后执行下列检查。

```sh
lean -j2 -DwarningAsError=true --root=../tests/lean -o test_propagation.olean ../tests/lean/test_propagation.lean
lean -j2 -DwarningAsError=true --run ../tests/lean/test_propagation.lean ../captures/rust.log ../captures/rattle.log
```

检查 `confirmed.log` 中各项公理依赖，复核 `confirmed-replay.log` 与 `captures/summary.json` 的计数。完整入口的翻译诊断不参与成功模块的编译。
