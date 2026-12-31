# 生产搜索路径及前端分支的精化

[源码](../../../tests/lean/test_search_chain.lean) 导入 [test_translation](test_translation.md)。本轮新增 14 条定理。函数名带 `sat.` 或 `rtl.` 等前缀时，证明引用的是 Aeneas 提取的 Lean 定义。参考函数和生产函数分开定义。所有带后置条件的定理都要求在给定不变量下该调用成功返回。

## 活动度与缩放

`operations` 将四个纯运算装入 `sat.Activity`。它是一个明确构造的值。没有额外公理，也不要求加法和乘法具有结合律或分配律。`Scaled` 表示下标之前的元素已各缩放一次，其余槽等于输入，总长始终不变。`scale_all` 以剩余长度度量证明原地循环终止及结果等于逐元素映射。`rescale_exact` 证明新增长因子触发阈值时，两处缩放都发生。否则仅改变增量。包括空向量、零号槽和恰好落在阈值上的输入。

整数模型用最小正次正规数 $2^{-1074}$ 为单位。`nearestEven` 使用商、余数和最低位选择最近偶数。`rounded_distance` 在除数为正时证明误差至多半个单位，等距时商为偶数。`roundUnits` 以 $2^{\max(0,\lfloor\log_2 n\rfloor-k-52)}$ 为间距量化 $n/2^k$。零输入取间距 1。`infinityUnits` 是最高有限区间上端的溢出哨兵。`grow64`、`shrink64`、`above64` 和 `plus64` 分别描述增长、缩小、阈值和加分。十进制常量先取对应的二进制双精度值。

| 常量 | 整数模型采用的值 |
| --- | --- |
| `1.035` | $4661225614328463/2^{52}$ |
| `1e-90` | $4586997231980143/2^{351}$ |
| `1e90` | $8843436600416711\cdot 2^{246}$ |

`rescale_units` 将通用定理实例化到上述非负分数模型。`underflow_tie` 检查两个半整数边界以及最小正次正规数缩放至零。`firstRescale` 使用模型计算首次触发位置，耗尽预算返回 `none`。`#guard` 和 `#eval` 对 6100 步给出 `some 6024`，属于可执行复核。尚未证明实际的 Rust 或 Rattle 浮点指令与整个整数模型逐位等价。Rattle 快速 DIMACS 搜索使用整数活动度，适用范围另计。

## 传播、最小化和回跳

- `record_exact` 在赋值为空、三个索引和轨迹容量合法的前提下，证明真实 `record` 同时更新有符号赋值、原因、层级和轨迹，完整结构的其余部分不变。
- `addr` 取监视项另一文字的绝对变量地址。`Visited` 是按绝对槽位记录的归纳关系。已满足分支必须持有非零文字，未赋值分支必须记录赋值与来源。`Complete` 在无冲突时要求扫描完整区间，在有冲突时给出首个失配的实际槽位、非零异值和子句号。`InBounds` 要求跨度、下标合法及足够轨迹容量。`binary_loop` 证明循环按递减的剩余槽数完成。`binary_exact` 从事件桶号查出实际跨度再应用该结论。还需从装桶及后续迁移推出监视项确实代表对应的二元子句。
- `supported` 接受支点、根层或在活跃切面中的原因文字。`redundancy_exact` 对给定完整原因切片证明生产扫描返回真当且仅当每个文字都满足该条件。它不负责证明原因行的选择及消解过程的完整逻辑蕴含。
- `undo` 从轨迹末端逐个清除层号高于目标的赋值，遇到第一个保留层即停。`rollback_exact` 证明生产扫描的赋值向量、消费位置、目标层及其余字段。外层 `rewind` 负责按返回值截断实际向量，该标准库调用未被计入本定理。

## 前端到模型的接口

`select_exact` 检查每个条件分支的活跃状态和累积命中状态。`arms` 逐次调用生产选择器，`FirstMatch` 直接检查前缀中是否有真条件。`arms_exact` 证明任意长度序列只在父层启用、之前未命中且本项为真时激活。本层 `else` 视为最终真条件。完整指令扫描与嵌套栈还需单独证明。

`escapeValue` 枚举单字符转义，`escape_exact` 在所有字节上验证单字符映射与拒绝。八进制、十六进制、拼接与最终位宽由外层处理。`wordByte` 定义宏名词片内的 ASCII 字符，`macro_boundary` 复用 `scan_first`，直接证明扫描在首个范围外字节或末端停止。首字符和整行合法性由调用者检查。

## 提取和复核

在 server_6 隔离目录 `results/solver-verification/repair/decision/refinement/translation/chain/spans/`，按上一轮 Charon 与 Aeneas 流程提取。保留原有入口，增加 `sat::next_bump`、`rtl::select_arm`、`rtl::macro_word`、`elab::escape_byte` 和 `verified/entry.txt` 中的通用转调。核对 `sat.rs` 生产前缀及其他源文件，入口仅追加在提取副本。`audit_queue` 调用 `propagate_queue`，`audit_resolve` 调用 `analyze`，`audit_rewind` 调用 `rollback`。计时、学习行清空和向量截断仍在生产调用方。

在 `verified` 内先生成 `Logicsat.olean`，依次编译 `test_rup_force`、`test_watch_bucket`、`test_cdcl_source`、`test_translation` 和 `test_search_chain`。每项执行 `lean -j2 -DwarningAsError=true --root=../tests/lean -o NAME.olean ../tests/lean/NAME.lean`，逐项检查同名日志及公理清单。`#print axioms` 只允许本轮实际出现的 Lean 基础依赖。诊断中未完成的生成物与这里的成功模块隔离。
