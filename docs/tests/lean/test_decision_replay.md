# 实际程序与 Lean 参考搜索的交叉检查

[入口文件](../../../tests/lean/test_decision_replay.lean)导入[已证明的参考搜索](test_decision_chain.md)，用 `#eval` 实际启动 Rust 与 Rattle 程序。每个进程都接收普通输入，判定之后才由独立检查器核对结果。这里记录的是实测结果。Lean 内核没有逐行证明文件系统和外部进程的行为。

## 运行

在项目根目录按[参考搜索说明](test_decision_chain.md)编译前置模块，再指定两份实际可执行程序和一个新目录。新目录的父目录应已存在。测试会保留源文件、公式与回复，不覆盖已有运行。

```sh
export LEAN_PATH="$PWD"
export LOGICSAT_RUST="$PWD/rust/target/debug/logicsat"
export LOGICSAT_RATTLE="$PWD/results/solver-verification/repair/logicsat.verdict"
export LOGICSAT_OUT="$PWD/results/solver-verification/repair/decision/replay-$(date +%s)"
lean -j2 -DwarningAsError=true tests/lean/test_decision_replay.lean
```

`required` 拒绝缺失和空的环境变量。`ensure` 对任一不符合条件的记录立即报错。`runTool` 以参数数组启动程序。默认路径移除 `LOGICSAT_PROFILE`，强制通用路径设为 1。`exercise` 循环调用同一组测试。必须同时核对 Lean 退出码、全部完成记录和输出文件。即使 `#eval` 打印部分成功信息，编译有错误的轮次也不能算作通过。

## 两条文本分支如何连接到轨迹

`records` 按行分词，`reportsModel` 要求首个非空记录完整匹配 SAT 标签。`reply_exact` 展开实际的 `verifyOutput`，在输入解析成功、回复被接受的前提下，证明 SAT 标签当且仅当公式有模型。它使用完整的首记录而非字符串前缀。`reply_search_exact` 进一步证明参考搜索返回无解当且仅当该接受的回复不报告模型。`reported_trace` 将该结论与 `bounded_exact` 串接，前提包括解析出的公式与参考的违反条件 CNF 一致。

这里保证的是给定解析规则下的判定。一份由其他编译器重新编号、优化或重排的 CNF 需另证语义对应，不能仅凭同一个设计名套用 `reported_trace`。实际交叉检查对各工具的导出公式分别求解和回放。检查器拒绝的回复不产生 SAT 或 UNSAT 结论。

## 独立输入与判定

1. `normalDB` 将子句的两个三进制位解释为两个变量的缺席、正极性或负极性，形成九条规范子句。取其任意子集，得到 512 个公式。`writeDB` 生成标准 DIMACS。`exhaustiveCNF` 遍历四个布尔赋值并与参考搜索对照，随后核查三个入口的模型或 RUP 轨迹。此处 DIMACS 的 1 和 2 都是自由变量。
2. `bit` 从函数编号读取真值，`digit` 输出单个位。`design` 分别产生最小项析取和嵌套选择的两种 Verilog 写法。`lhs`、`rhs` 在 Lean 中独立构造对应的二态位表达式。每个函数先核对全部四个输入，再交叉配对。`verifyRTL` 校验顶层状态、退出码、反例的两个输入和两侧输出。不同入口可以选择不同但真实的反例。
3. 对每个配对，程序导出不固定输入和分别固定四个输入的五份 CNF。`dimacs` 读取规范化公式，拒绝错误头部、行数或文字。`checkAnswer` 要求参考搜索给出确定结论。`verifyFormula` 检查参考模型满足全部子句，再要求程序求解同一文件，并用 `verifyOutput` 检查模型或反驳。`replayPins` 把参考模型和实际模型分别还原为真值表行，检查这行确有差异，固定输入时还必须等于请求行。这里仅对此处声明顺序为 `a,b` 的两个输入使用 CNF 编号 2 和 3，编号 1 是真终端。
4. `boundary` 在 `y=a` 上同时要求 `a=0` 和 `y=1`，要求程序返回无解假设诊断和退出码 2。时序样例在复位后从零开始，一侧捕获输入，另一侧保持零。要求深度 1 返回 `BOUNDED 1`，深度 2 给出第 1 帧输入 1、该帧输出均为 0、第 2 帧输出分别为 1 和 0 的反例。

## 结果

| 每个程序入口 | SAT | UNSAT | 合计 |
| --- | ---: | ---: | ---: |
| 规范双变量公式 | 95 | 417 | 512 |
| 固定输入的 RTL 导出公式 | 512 | 512 | 1024 |
| 自由输入的 RTL 导出公式 | 240 | 16 | 256 |

三条路径为 Rust、Rattle 默认和 Rattle 强制通用。合计 5376 份求解回复，其中 2541 份满足模型、2835 份无解证明。另有 768 次顶层等价判定、9 次边界检查和 512 次基于两套模板的 Lean 差异图搜索。不同入口重复使用相同输入，不能将总次数解释为独立电路数量。默认 Rattle 允许回退，不能推断所有调用都进入快速内核。

最终记录在 `results/solver-verification/repair/decision/`。`verified.log` 保留完整运行的退出码。`verified-replay.jsonl` 每行依次存放相对文件名和文件内容，保留本轮 10539 个文件。`verified-receipt.sha256` 关联验证脚本、实际二进制及记录。此测试不采集性能，不改动冻结计时驱动或私有数据集。
