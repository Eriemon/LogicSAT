# tests/lean/test_algorithms.lean

[算法主文档](../../algorithm-theory.md)给出实现位置、数学推导与应用边界。[本文件对应的 Lean 源码](../../../tests/lean/test_algorithms.lean)只导入 `Std`。它独立检查现行推理和候选重写的数学模型，不读取产品代码、数据集、参考结果或计时记录。

## 运行和判定

在含 `tests/lean/test_algorithms.lean` 的目录下执行下列命令。`lean` 应指向 Lean 4.19.0 工具链，输出放在临时验证目录。此次在 server_6 的 `results/lean-algorithms/` 中使用该目录下的 `./lean-4.19.0-linux/bin/lean`，没有更改系统默认工具链。

```sh
lean --version
sha256sum tests/lean/test_algorithms.lean
lean -DwarningAsError=true -o test_algorithms.olean tests/lean/test_algorithms.lean
```

检查退出状态为 0，确认产生非空 `.olean`，并读取末尾的 `#print axioms` 输出。任何报错、缺失的定理、占位证明或未说明的公理都不能计为通过。检查记录在本地忽略路径 `results/lean-algorithms/check.log`。

| 核验项 | 本轮结果 |
| --- | --- |
| Lean | 4.19.0，Linux x86_64，编译器提交 `6caaee842e94` |
| 源文件 SHA-256 | `f5079ca556b8cd5385ffe3e8cd46e13a9730bea2513d55312f2f690df5fb76c5` |
| 检查范围 | 36 条命名定理、4 条边界示例，全部通过 |
| 公理 | 依赖并集为 `propext`、`Quot.sound`、`Classical.choice`，没有 `sorryAx` |

三个标准公理分别涉及命题外延、商类型相等和经典选择。定理输出中的空依赖表示该条定理不使用公理。修改源码后应以新一轮检查结果为准。

## 函数与定理索引

### 1. 比较与门编码

`mismatch` 对已经对齐的布尔输出对逐个做异或并取或。`mismatch_zero` 用列表归纳证明零结果等价于逐对相等，空列表的结果也为零。产品仍需验证端口集合和宽度。`split_control` 检查任意一位控制的两个分支合起来覆盖原谓词。

`andRows`、`xorRows` 逐条对应通用 `emit_cnf` 的三条与门子句和四条异或子句。`and_rows_exact`、`xor_rows_exact` 分别穷尽输入和输出三个布尔量，证明满足子句当且仅当输出等于门运算。取反边由已传入的布尔值表示。

### 2. 支持集、枚举和反例排序

| 模型入口 | 定理 | 检查内容 |
| --- | --- | --- |
| `Expr`、`Env`、`eval`、`uses` | `cone_agreement` | 环境将原始编号映射到布尔值。常量、输入、反相和任意纯二元门按树递归解释。两个环境在所有被引用输入上一致就有相同输出。 |
| `mark` | `mark_exact`、`mark_nodup` | 用传入列表积累输入，已出现的编号不再加入。结果覆盖原列表和表达式使用的全部编号，且无重复初态保持无重复。 |
| `put`、`enumerate` | `enumeration_size`、`enumeration_covers` | 从全零环境开始，为每个位置生成取假和取真两组。长度为 $2^k$，覆盖任意原赋值在该列表上的取值。重复编号会造成重复行。 |
| `eval` 和 `enumerate` | `projected_search`、`marked_search` | 前者接受任意覆盖相关输入的列表，后者直接使用空表起步的 `mark`。正向构造投影赋值，反向直接使用找到的完整环境。 |
| `rank` | `outside_zero`、`projected_minimum` | 证明枚举集外的位为零。按给定编号列表对置一位累加 $2^i$，投影不会增大数值。因此若某一真实命中不大于任何投影命中，它也是原域最小命中。 |
| 多个违反表达式 | `split_search` | 交换赋值与输出的存在量词，为每个输出独立投影。不能在投影前删去该输出受到的公共约束。 |
| 256 位分批 | `wide_batches`、`batch_ratio`、`lane_index` | 验证 $8+k$ 位的完整批数、少枚举 $r$ 位时的批数比及四个 64 位通道的下标分解。没有建模 SIMD 指令实现。 |

`enumerate` 的列表顺序由分支构造决定。最小值定理按 `rank` 比较，不能由列表首项直接推出。`mark` 按语义树递归，真实 DAG 的去重与拓扑访问仍需产品层验证。

### 3. 加法与操作计数

`SumTree` 表示只含叶值和二元加法的树。`modular` 在每个节点按同一个模数截断。`flatten` 用拼接定义参考叶序列，`collect` 携带后缀，右子树先形成尾部，左子树再放到前面。`collect_correct` 对任意后缀证明输出一致。

`total` 用自然数递归求和。`total_append` 证明拼接求和可拆分，`total_perm` 对列表排列的构造归纳，覆盖相邻交换和传递。`modular_flatten` 将中间取模推到树根。`equal_multisets` 合并这三步和收集定理，证明两个叶序列互为排列时任意字宽的结果相同。实际应用按每个输入赋值解释叶值。

`duplicate_carry` 将同列两个相同项合并到下一列。`carry_reuse` 在两操作数都小于模数时分有无溢出两支，验证无符号比较和进位的关系。

`copied` 累加所有内部节点新建列表的长度，`emitted` 每遇到一个叶就计一次。`emit_count` 将发射次数与实际收集列表的长度对应。`chain` 以 $n$ 个加法节点构造含 $n+1$ 个叶的左深树，`chain_cost` 在该树族上证明两种计数的闭式。计数不含排序、表查找、分配器、共享图缓存或内存带宽。

### 4. 分段除法

`corrected` 按符号把非恢复余数修正为标准余数，`nonrestoring` 将正负两支化为同一个整数式。`digit` 和 `nextRem` 分别返回本次商位与余数。`div_step` 使用旧余数小于除数、新位至多为 1 的前提，得到单步分解和余数界。

`DivState` 保存已读前缀、商、余数。`valid` 同时要求分解成立和余数有界。`advance` 从高位到低位读一个布尔输入。`div_invariant` 对剩余位列表归纳，适用于任意有效起点。`div_result` 从零态出发，证明最终商、余数等于 Lean 自然数的除法和取模结果。要求除数严格为正。

### 5. 分段映射

`Table` 把编号映射到自然数代号和整数文字。`lookup` 在代号不符时返回 0，`store` 同时写代号及文字。`fresh_empty` 表明新代号大于所有旧代号时读取结果全为零。

`writeAll` 与 `denseWrites` 分别对带标记表和普通表按相同顺序覆盖写。`same_reads` 对写入序列归纳，使用写入位置相同和不同两种情况保持逐点相等。`stage_reads` 从全零参照表开始应用这一结论。`next_fresh` 证明本段写入后所有标记均小于下一代号。自然数不会回绕，产品的有限位宽计数器还需单独防护。

`stamp_break_even` 只比较两种方案的等宽字段写次数。读标记、首次分配与额外内存占用需要另行测量。

### 6. 时序与边界示例

`trace_agreement` 先由初态和一步闭包归纳出任意帧的状态关系，再应用输出相等条件。状态类型可以不同。该定理以共同输入序列和确定的转移为前提。

文件末尾的四条 `example` 分别展示漏标唯一输入会丢失反例、先截断后扩宽与直接宽加法不同、两个置零候选不能无条件合并、代号重用会读到旧文字。它们用于限制变换前提，不依赖任何数据集样本。
