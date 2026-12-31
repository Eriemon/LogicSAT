# 从 RTL 展开到 SAT 判定的 Lean 证明

[证明文件](../../../tests/lean/test_decision_chain.lean)导入[已有的门子句和 RUP 证明](test_solver.md)。[程序交叉检查](test_decision_replay.md)使用该文件中的参考求解器。生产代码的映射、约束和未完成项见[总报告](../../solver-verification.md)。

## 顶层结论

`final_decision` 对任意二态位表达式、任意给定的两侧初始状态、共同输入表达式序列及输入约束成立。它证明 `judge` 的返回值满足 `verdictSpec`。`Admissible` 要求输入序列非空、输出非空且两侧输出数量相等。位对应顺序由调用者确定。

令 $G(v)$ 为约束在自由赋值 $v$ 下的值，$T_A(v)$ 与 $T_B(v)$ 为从指定初态开始、在每次状态更新前采样到的输出列表。对于有效的比较，待解的反例命题是

$$
\exists v.\ G(v)\land T_A(v)\ne T_B(v).
$$

| `Decision` | 已证明的后置条件 |
| --- | --- |
| `unknown` | 比较的帧数或输出形状不满足上述要求 |
| `inconsistent` | 比较形状有效且不存在满足约束的输入 |
| `bounded` | 至少有一个满足约束的输入，且所有满足约束的赋值都产生相同的有限输出轨迹 |
| `different v` | 返回的原输入赋值满足约束，且重算两侧轨迹确有差异 |

`judge` 首先检查形状，再单独求解输入约束，最后求解违反条件。因此它不会用空输入域证明等价。表内 `unknown` 的范围仅适用此参考判定器。产品还可能因超时、语法限制或资源耗尽返回未决。

## 1. 搜索、单位传播与完备性

`setLit` 只改写一个变量使给定文字为真。`residual` 删除已经满足的行，从剩余行移除同一变量的所有出现。`sat_cons`、`assigned_true`、`setLit_id` 和 `filter_exact` 分别处理子句首项、赋值结果、重复赋值和过滤的精确含义。`residual_exact` 以公式列表归纳，给出逐赋值的等价式

$$
v\models F|_{\ell=1}\iff \operatorname{setLit}(v,\ell)\models F.
$$

`HasModel` 是满足赋值存在性。`take_branch` 保留已经使 $\ell$ 为真的模型。`unitLit` 找到某一单文字行后，`unit_mem` 证明该行存在，`unit_exact` 证明略过相反分支安全。没有单位行时，`branch_exact` 证明两个极性覆盖全部可能的模型。相同文字重复出现、互补文字同处一行时也可应用这些定理。

`solve` 先检查空公式和首行为空的情形，然后在剩余预算下进行单位传播或按首个文字分支。`Answer` 区分模型、无解和预算耗尽。只有第一分支已经判无解时才继续尝试第二分支。`liftAnswer` 在递归返回时恢复赋值。`Sound`、`lift_sound` 和 `solve_sound` 保证任何预算下，返回的模型都满足原式，无解结论都排除原式的模型。预算耗尽不产生真值结论。

`mass` 是文字出现总次数。`mass_cons` 和 `mass_le` 分解和限制剩余规模，`mass_unit`、`mass_branch` 证明每个真实递归分支至少消去一个文字。`solve_complete` 因此证明初始预算至少为 `mass` 时不会耗尽。`search` 选取此预算，`search_exact` 得出无解当且仅当没有模型。该界限制递归路径深度，不能据此推断搜索树节点数为线性，也没有给出生产版 CDCL 的终止界。

## 2. 位表达式与 CNF 的双向对应

`Wire` 的构造是输入位、常量、取反、AND 或异或。`value` 直接解释表达式。`need` 返回包含所有输入编号的上界。CNF 编号 1 是真终端，输入 $i$ 放在 $i+2$。`lower` 从该上界开始递归分配新门，先构造左子树，再从其结束位置构造右子树，最后放置父门。`Net` 保存输出文字、逆拓扑序的门表和下一可用编号。取反只修改文字极性。

`rangeOK` 描述新编号区间和输入早于输出。`earlier_fresh` 证明后分配的编号不会出现在先前门中。`ordered_append` 给出逆拓扑序列表安全拼接条件。`Correct` 将区间、拓扑顺序和语义合在一起。`lower_correct` 对表达式归纳证明这些条件，`circuit` 与 `circuit_correct` 自动选择有足够空间的起点。此处不再假设参考编译器输出天然满足 `ordered`。

`pins` 从门图赋值恢复原始输入。`no_live` 说明只观察输入时没有门需要保留。`input_agreement` 限制表达式对输入的依赖范围。`need_terminal` 确认终端在保留范围内。`realize` 用此前已证的 `extend_cone` 从任意输入构造所有门的赋值。即使表达式为假，门方程也可满足，防止用错误门方程排除真实输入。

`observed` 把输入编号作为投影根，`query` 使用从 Rust 或 Rattle 提取的真实 AND 与异或子句模板。`rtl_cnf` 将有解性双向连接到原始表达式。`replay` 给出更强的模型结论，任一满足裁剪公式的赋值直接取其输入部分就能使原表达式为真。

## 3. 多帧语义

`disj` 经德摩根律实现或，`mux` 组合两条带条件的路径，`disj_eval` 和 `mux_eval` 按布尔真值检查。`substitute` 替换任意输入，`subst_eval` 证明替换后求值与先求各输入的值再解释原表达式一致。

`Bundle` 表示一组符号位，`readBundle` 逐位求值。`join` 把局部偶数位解释为状态位，奇数位解释为输入位，`join_eval` 证明该组合与读取可交换。这是参考模型的局部编号约定。外部输入序列可以共享变量，独立帧需要由调用者提供不同的输入编号。

`Machine` 保存下一状态表达式和输出列表。`mismatch` 逐位对比，`mismatch_eval` 把差异为零等价到全部输出一致。`advance` 从同一份旧环境替换所有下一状态位，`advance_eval` 与 `outputs_eval` 分别证明状态和输出的替换语义。`unroll` 逐帧构造差异析取，`trace` 直接执行两侧转移。`unroll_exact` 对帧列表归纳，证明全窗口差异为假当且仅当完整轨迹相等。

`SameTrace`、`violation` 和 `violation_exact` 将共同约束与轨迹差异合并。`bounded_exact`、`bounded_witness` 和 `bounded_decided` 分别证明有限窗口的无解判定、反例重放与完整预算下的可判定性。`checked_trace` 进一步允许任意外部求解器提供模型或反驳，前提是独立检查器接受了与参考公式绑定的回复。

## 4. CDCL 规则的正确性条件

`agrees` 表示模型使轨迹上的所有文字为真，`denied` 要求某行的每一个文字的反文字均在轨迹中。`denied_false` 推出原行必假。与 [Rust 传播](../../../rust/src/sat.rs#L248)和 [Rattle 通用传播](../../../rattle/src/general/sat.rt#L243)对应的规则如下。

| 定理 | 条件与效果 |
| --- | --- |
| `blocker_true` | 阻塞文字必须属于该行，若轨迹使其为真，跳过该行安全 |
| `watch_swap` | 将失效监视位与任意候选位交换不改变整行真值 |
| `watch_unit` | 一个监视位为假且尾部无替换时，任何满足行且符合轨迹的模型都必须使另一个监视位为真 |

`Learned` 的构造包括现有前提、已验证 RUP、保留旧文字的重排或放宽、沿互补支点归结。`learned_true` 证明任意长度的这些推导保持原有模型。去掉真实的非重复文字需要额外推导，不能只靠重排规则。

`Reach` 分开保存初始公式、现有数据库、决策或临时假设以及传播轨迹。它描述开始、决策、单位写入、学习、缩减数据库与回跳。回跳要求有同一初始公式下的已证明检查点。`reach_sound` 证明任何初始模型都满足当前数据库，若它还符合当前决策，则符合全部传播结果。`conflict_sound` 只排除当前假设下的模型。`root_conflict` 只有在决策为空时才推出全局无解，`rtl_root_conflict` 将这个结论传回原始有限输出轨迹。

这些规则没有证明生产程序的每一次数组写入和监视表迁移都能构成 `Reach` 的一步，也没有证明第一唯一蕴含点实现总能产生 `Learned` 的推导。生产版的运行证据与这组条件分开报告。

## 5. 复核

在对齐的源码根目录运行，先生成前置模块，再编译本文件。Lean 4.19.0 中测试文件末尾有六个封闭示例，检查预算不足、矛盾单位、不可满足的约束、空窗口、复位后一帧一致和第二帧出现差异。`flop` 捕获输入，`zero` 保持零，`reset` 初始化为零，`sample` 选择各帧的输入。

```sh
export LEAN_PATH="$PWD"
lean -j2 -DwarningAsError=true -o tests/lean/test_solver.olean tests/lean/test_solver.lean
lean -j2 -DwarningAsError=true -o tests/lean/test_decision_chain.olean tests/lean/test_decision_chain.lean
```

本轮 `final.log` 中的 50 条具名定理均有公理报告，依赖并集为 `propext`、`Classical.choice` 和 `Quot.sound`。未使用占位证明。上游模板提取过程和命令行读写仍在本文件证明边界之外。
