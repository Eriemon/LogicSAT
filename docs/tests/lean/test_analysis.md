# 生产冲突分析、赋值映射与舍入证明

本轮回跳和重启的新增结论见 [回退闭包](test_rollback.md)、[完整回跳候选](test_rewind.md)和 [RUP 公式替换](test_restart.md)。下文描述先前对应提取物，不将后续候选等同于默认程序。

[源码](../../../tests/lean/test_analysis.lean)导入 [test_reachability](test_reachability.md)。本文件的结论分三层。`sat.Search.analyze`、`sat.Search.record` 等名字指向 Aeneas 生成的实际 Rust 函数。`AnalysisPath`、`Pass` 和 `Execution` 是独立的数学关系。`revisit` 与 `quiet` 是实际证书检查器的运算。Rust 生产函数定理的结论不能自动推广到 Rattle 生成的机器码。

## 冗余检测与最小化

`rowAt` 用两条相邻偏移定义一个有效子句切片。`reasonAt` 区分决策和有原因的赋值，检查原因编号、行边界以及文字对层号和标记数组的可索引性。`justified` 的三个成立条件是同一变量、零层或仍有标记。`redundant_loop` 以尚未读到的原因文字数为终止量，证明扫描在首个缺少依据的文字处失败。`redundant_exact` 接入生产原因表和真实子句，证明扫描结果的充要条件。决策没有原因，不能删除。

`Work` 给出标记数组、原地学习缓冲区、最高回跳层、保留计数与读位置。`scan` 把该元组送入生产循环体。`compact` 先写保留位置，严格出现更高层才与槽 1 交换。`Effect` 将不写行的删除分支与写回分支分开。`minimize_step` 逐项证明先清当前变量的标记、再查原因、必要时写入和交换，游标必前进一格。相同最大层时没有额外交换。

`Pass` 是由这些操作生成的数学路径。`compact_mem` 证明覆盖写和交换不会引入输入行外的文字。`SoundRow` 要求初始行中每个变量具有合法的标记、层号和原因存储。`minimize_loop` 从一次初始边界检查推出后续所有处理位置仍可读写。其不变量包括 $1\leq kept\leq i\leq |row|$、行长和标记表长度不变、行内容仍是原有文字的子集。终止量为 $|row|-i$。返回缓冲区只取前 `kept` 项，后缀可能含有旧值。未假设被删除文字集合、输出行顺序或回跳目标。

## 第一唯一蕴含点循环和外层函数

`Frame` 与 `Finish` 对应 Aeneas 的继续与停止元组。`pack`、`search`、`remaining` 在生成字段、生产堆和游标之间转换。`enabled` 明确当前原因行访问和计数前提。`Picked` 规定最高层活动下标中的最新者、停止或继续、未决数、原因编号、分数、标记和低层尾部。所有未被此次操作修改的字段都须保留。

`AnalysisPath` 从给定堆开始，只允许这些数学步骤。`decreases` 从支点属于严格小于旧游标的活动集合证明游标下降。`analyze_first` 对整个 `analyze_loop0` 应用良基递减证明，使用 [production_pick](../../../tests/lean/test_reachability.lean) 连接每个生产步骤。该结论的 `ready` 前提仍然量化路径上的每个数学状态。它要求每一步有界且活动计数与真实轨迹相符。不能将其当作任意生产入口都满足这些条件的证明。

`finished` 组装停止元组，`firstCut` 从单独的 0 占位符开始描述完整第一阶段。`cutRoom` 要求可获取并安全取反支点赋值，且写入后的候选行符合 `SoundRow`。`analyze_exact` 连接生产 `analyze` 的占位符写入、整个支点循环、实际赋值读取、取反、槽 0 写回和整个最小化循环。证明对真实返回的标记、缓冲区、保留数和回跳层成立。`resolve` 的缓冲区移交和截断、`drive` 中的回跳与入库、增量假设和超时尚未全部精化。数学遍历与独立证书检查器之间仍需一般性构造证明。

## 从生产轨迹读取证书

`key_val` 对所有 i32 位型证明生产无符号绝对值的下标等于整数绝对值，包含最小负数。`sourceNumber` 编码缺失原因和零起始库下标。`atRank` 根据真实 `log` 索引，逐项读取值、原因、层号和轨迹序号。`mirror` 要求长度与每一项均对应。`record_mirror` 由实际的三个覆盖写和一次追加证明先前各项均保留，新增项精确匹配。回跳后未占用槽里的层号和原因可能是旧数据，不将其解释为赋值。

`aligned` 将证书数据库各行绑定到物理偏移区间，允许监视交换产生的排列。`representsSearch` 合并行关系、逆序轨迹与证书执行。`record_refines` 证明当原因与赋值通过 `checkPush`，且容量、空槽条件成立时，实际生产记录保持对应关系。`heap_reason` 可由任意已配对轨迹项的序号和非零原因号找回物理原因行。未从生产传播的所有分支自动导出 `checkPush`，也没有证明全部自由槽、分配容量、物理监视表与重启的闭包。

## 参考舍入与回放检查

`bitRound` 对 $n/2^k$ 使用保留位奇偶、保护位和更低位非零标志决定是否进位。`bit_round_exact` 以整数余数分解证明它与最近偶数舍入等价，包括 $k=0$。`quantize` 按二进制有效精度选择网格，用移位放回最小次正规单位。`quantize_exact` 与 `unique_quantized_bits` 分别证明整数模型等价和合法非负输出编码唯一。输入是无界自然数或二的幂分母。这里没有把硬件加法和乘法等同于该模型，更未覆盖 NaN、负值、负零及非默认舍入环境。

`watch_order` 证明证书检查器实际接受的每次监视访问只会排列该行。`false_value` 与 `no_unpropagated` 证明无重复文字的冲突或单位子句必然挡住下一次决策检查。是否对所有生产路径保持了完整的待查行集合仍需证明。

## 运行与边界

在 server_6 的 `results/solver-verification/repair/certification/verified` 设置 Lean 4.38.0-rc2 及 Aeneas 隔离路径。先编译与上轮相同的六个前置模块，再按 [CDCL 说明](test_cdcl_chain.md) 编译事件回放模块和 [可达性说明](test_reachability.md) 中的前置模块。最后运行

```sh
lean -j2 -DwarningAsError=true --root=../tests/lean -o test_analysis.olean ../tests/lean/test_analysis.lean
```

`checked.log` 保存 18 条结论的逐项公理依赖。`verified-events/` 的复测与 `ordered/` 的输入逐字节核对。已撤回的字节解析候选见 [test_radix](test_radix.md)，它只在候选提取目录编译。
