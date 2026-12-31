# tests/lean/test_solver.lean

[源码](../../../tests/lean/test_solver.lean)在 Lean 4.19.0 下检查两版生产门子句、反向逻辑锥和独立的模型及 RUP 复核器。具体执行记录、原生证明失败点和覆盖边界见[实现级验证记录](../../solver-verification.md)。

## 使用方法

从含 `rust/src`、`rattle/src`、`tests/lean` 的项目根目录执行。源文件变更后重新执行 Lean，不能只加载之前产生的对象。源文件在展开阶段通过相对路径读取，外部构建缓存不会自动感知这些读取。

```sh
mkdir -p results/solver-verification
lean --version
lean -DwarningAsError=true -o results/solver-verification/solver.olean tests/lean/test_solver.lean
lean --run tests/lean/test_solver.lean formula.cnf reply.txt
```

最后一行使用准备好的公式和实际输出文件。也可以在同一命令末尾依次追加其他公式与回复路径。`main` 按对读取，接受时输出 `ACCEPTED`，推导未通过时输出 `REJECTED`。全部接受时返回 0，出现推导拒绝时返回 1，参数或格式不受支持时返回 2，文件访问错误由 Lean 的 I/O 异常报告。检查证明时还应确认 `#print axioms` 结果与源码定理逐条对应，且没有占位项。本轮 23 条定理只使用到 `propext` 和 `Quot.sound` 两种标准公理。

## 源码提取与门语义

* `between` 要求起始标记唯一且终止标记存在。`rows` 只接受 `emit_cnf` 中指定与门或异或分支的逐行 `emit` 及末尾输入对。`pin` 为 $a,\neg a,b,\neg b,y,\neg y$ 指定六个局部标签，无法识别时停止展开。
* `masks` 从 `LANES` 读取恰好六个 16 位十六进制数，每个对应一个 64 位通道字。`gateRows%` 和 `laneMasks%` 读取文件并将有限数据展开为 Lean 表达式。`rustAnd`、`rustXor`、`rtAnd`、`rtXor` 和 `lanes` 保存这些值。读取与解释是信任边界，提取器并不解释任意源语言控制流。
* `pinValue` 将标签解释为布尔端点。`holdsRows` 对每行取或，再对所有行取与。`same_templates` 检查双版本的模板相同。`and_correct` 和 `xor_correct` 穷尽三个端点，检查每个门关系的双向等价。`lane_layout` 对输入号 $i<6$ 和赋值序号 $j<64$，逐位检查掩码第 $j$ 位是否等于 $j$ 的第 $i$ 位。
* `Val` 是变量到布尔值的赋值，`Lit` 是编号和负号标记，`Row`、`DB` 分别表示子句和公式。`neg` 翻转标记，`val` 解释文字。`sat` 要求每个子句至少一个文字为真。`neg_val` 证明文字翻转与布尔取反一致。
* `Gate` 保存门类型、两个输入和输出文字。`plug` 把局部标签替换成实际文字，`rowsFor` 选择实现及门型，`emit` 构造实际子句。`equation` 是直接的布尔关系。`plug_val`、`gate_exact` 将三个端点的真值表提升到任意带符号编号，包括重复输入。
* `encode` 加入真终端和目标单位子句，再串接各门的子句。`valid` 直接要求终端、目标和全部门方程成立。`encode_exact` 按列表归纳证明每个赋值下两者等价。`model_sound` 给出有模型方向，`refutation_sound` 在存在反驳推导时排除模型。

## 锥裁剪与模型补全

`roots` 包含终端 1、必须为真的目标和仅观测的投影变量。`cone` 按消费者在前的顺序递归，输出活跃时才保留该门并加入扇入。`conforms` 描述一组门方程，`agreeOn` 表示两份赋值在指定编号上一致。

`freshFor` 检查给定编号没有出现在一个门的端点中。`ordered` 要求当前门不引用自己的输出，且输出编号在剩余门的全部端点中都不出现。这给出模型补全时允许覆盖位置的充分条件。它没有自动验证生产程序传入的每一张图。

`restrict_cone` 证明完整模型可限制到被保留门。`assign` 在一个编号上覆盖值，`unaffected` 证明不相关门的方程仍然成立。`extend_cone` 先递归补全尾部，再保留活跃输出或重新计算被删门的输出，包括负号。`projected_cnf` 在这一构造上证明裁剪公式可满足当且仅当完整门图有满足目标的赋值。

## 独立反驳检查

`Forced` 有两种推导规则。临时假设取待证子句每个文字的反文字。单位推导从当前存活子句选一个文字，要求其他不同文字均已被反驳。`RUP` 要求能在这些前提下否定某个存活子句的每一个文字。

`forced_true` 对推导归纳，假设原公式有模型而候选子句为假，则每个被强制的文字在该模型中都必须为真。`rup_sound` 从冲突导出候选子句在任意模型中成立。`Closed` 允许以空子句关闭、追加已经证明的子句以及只保留存活子集。`closed_unsat` 证明任何这样的完整推导排除了初始模型。删除规则是逻辑模型的一部分，命令行解析器只接受追加式记录。

`unitFrom` 在当前数据库找一条单位理由，`propagate` 从反文字开始，逐轮追加可强制的文字。`propagate_sound` 对轮数归纳，证明返回的每项都有 `Forced` 依据。`checkRup` 检查是否存在被完全否定的行，`checkRup_sound` 将成功转换成 `RUP`。`checkTrace` 要求逐步成立且最后一行为空，`checkTrace_sound` 和 `accepted_unsat` 证明接受反驳就没有模型。

`checkModel` 由正文字构造赋值并逐行复算，`accepted_sat` 给出满足赋值的存在性。`accepts` 按回复分支选择上述检查器，`accepted_result` 通过锥裁剪定理把两支的结果联系到完整有序图。此结论有前提，既不证明求解器一定返回答案，也不证明所有正确证书都能被这个简单检查器接受。

## 文件格式和限制

`tokens` 处理空格与制表符。`parseRow` 要求每行末尾有 0，拒绝中间的 0 和越界编号。`verifyOutput` 要求 `p cnf n m` 后恰有 $m$ 行子句，模型为 `s SATISFIABLE` 和一行 `v`，反驳为 `c UNSATISFIABLE` 后接逐行子句。模型必须覆盖每个变量且不重复。每个候选反驳步骤使用 $n+1$ 轮传播。

该接口仅用于小型规范输入，省去了通用解析器支持的注释、多行子句、删除及提示。它不复用产品的双监视文字实现。传播时可能重复追加同一文字，输入规模和轮数会显著影响成本。接受性定理针对解析后的数据，文件系统读取、文本解码和真实输出与输入的绑定需要单独核对。
