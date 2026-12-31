# CDCL 状态与抽象规则的精化

[Lean 文件](../../../tests/lean/test_cdcl_refinement.lean)复用[原判定链](test_decision_chain.md)中的 `Learned`、`RUP`、`sat` 和 `agrees`。本轮 23 条具名定理及两个边界示例使用 Lean 4.19.0，日志为 `results/solver-verification/repair/decision/refinement/cdcl-proof.log`。这些定理对给定操作模型成立，[直接从生产函数提取的定理](test_cdcl_source.md)另外统计。

## 监视表的物理存储

`Span` 保存基址、有效长度、容量。`Arena` 记录存储结束位置、跨度表和数据。`owns` 按容量而非有效长度定义地址所有权。`Valid` 要求长度不超过容量、所有区间在存储内、不同桶占用的地址互斥。空跨度可以有相同基址。`entry` 把桶内偏移转为绝对地址，`write` 表示只更新一个位置，`lastOffset` 定位原末项。

`take` 从末尾填洞并把源长度减一。`push` 在有剩余容量时向原区间末端写入。扩容时，`doubled` 取 2 和原容量两倍中的较大者，`push` 在旧表末端建立新区，按原顺序复制目标桶原数据，再放入新元素。`move` 在覆盖前捕获原始项，因此目标桶即使重新分配也能取得正确的值。

| 定理 | 约束的行为 |
| --- | --- |
| `take_valid`、`push_valid` | 收缩源区和两种追加分支都保持跨度合法性和容量不重叠 |
| `push_destination`、`push_other` | 目标桶旧序列是新序列的前缀，新增项在末端，其他桶内容不变 |
| `move_source` | 合法删除使有效长度恰减一，非末项删除由旧尾项填洞。因此扫描游标须复查同一位置 |
| `move_others`、`moved_exact` | 目标长度增加一、末端等于被移走的项，其他桶的有效内容保持不变 |

这里的容量使用自然数。生产代码的容量乘二仍执行 `checked_mul`。该模型不保证机器容量永不耗尽，也没有证明分配器的实现。

## 第一唯一蕴含点

令冲突切面包含当前为假的文字，按当前层从新到旧扫描轨迹。`dropPivot` 删除所有同一有符号支点，`drop_mem` 给出精确的成员关系。若当前行是 $p\lor C$ 且有原因 $\neg p\lor R$，`pivot_step` 通过归结推出 $C\lor R$。`root_omit` 要求相反单位已经可导。`minimize` 要求其余原因文字都由去掉支点后的切面覆盖。它不允许凭已过期的标记省略某个前提。

`live` 要求切面上的当前层文字仍在待扫描轨迹内。`chronological` 要求逆序轨迹无重复，除最早的决策外，每个支点的原因可导且同层前提更早。`chronological_top` 给出轨迹成员的层属性。`analyze` 跳过不在当前切面的项，仅在还有其他同层文字时执行归结，到达第一个只剩一个当前层文字的切面就停止。`asserting` 要求返回的行可导，且仅首项属于当前层。`first_uip` 证明给定有当前层文字的可导冲突行和上述顺序条件时，一定返回这样的行。

`result_member` 证明被选文字确实出自当前层轨迹。`jump` 是其余文字的最高层，空尾部取 0，`jump_le` 给出逐项刻画。`backjump_asserts` 证明回跳层严格低于当前层，并且当尾部仍为假时，任意符合数据库的模型都必须令首项为真。`uip_propagates` 合并这些结论，只约束当前轨迹和实际参与归结的原因，不假定已撤销变量的旧层号都已清零。

生产代码额外维护 `seen`、原因编号、低层文字去重和原地截断。模型使用成员关系处理相同文字，尚未证明每个实际轨迹都能构造出 `chronological`。探针对每个实际冲突独立检查了原因次序、首项、回跳和删除依据。

## 增量会话

`Mark` 记录请求、已有赋值、层号和原因状态。`decisionAt` 识别请求中的同极性决策。`requestPrefix` 遇到缺口即停止，已包含的层可跳过。`prefix_covered` 对保留的每个新增层给出请求中的见证。`retained_decisions` 在旧轨迹的决策映射正确时，将满足新请求推到满足被保留决策。

`Persistent` 只允许用永久数据库验证过的 RUP 追加。`permanent_exact` 证明任意多次这样的学习逐赋值保持模型集合。`queryModel` 将本次假设单独合取，`across_queries` 因此对任意下一批假设均成立。`rejected_query` 要求临时假设的否定析取通过验证，只排除这一批。`base_conflict` 需要不带临时条件的空子句推导。这一区别阻止将相反假设产生的冲突泄漏到下一次询问。

## 复核

在含生产源码的隔离副本中按前置说明编译 `test_solver.lean` 和 `test_decision_chain.lean`，设置 `LEAN_PATH="$PWD"`。运行 `lean -j2 -DwarningAsError=true tests/lean/test_cdcl_refinement.lean`，检查退出码和所有公理清单。组合探针、覆盖数及故障对照见[运行检查](../benchmark/test_refinement.md)。
