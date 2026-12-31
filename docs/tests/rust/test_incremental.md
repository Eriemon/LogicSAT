# tests/rust/test_incremental.rs

这是由 `rust/src/main.rs` 在测试配置中引入的进程内测试，使用产品实现的 `sat::Session` 和独立复核器。

- `learned_clauses_survive_only_under_the_common_base` 用一个由条件变量控制的冲突和一个固定单位构造基础公式。依次验证包含反向文字的前缀、重复假设、冲突假设、空假设、未登记变量、限时退出与后续恢复。最后用较弱公式重新建库，要求先前被排除的赋值可以成立。
- `incremental_answers_and_models_match_truth_tables` 以可复现的种子产生 48 个七变量公式，每个上下文连续处理 64 个查询。对每次调用穷举 128 个候选赋值，再把 SAT 的模型逐句代回共同公式和本轮假设。3,072 个判定均要求与独立穷举一致。任何未决或证明错误都会令测试失败。


## 模型复用

`witness_reuse_checks_all_assumptions_including_prefix` 在稀疏编号公式上取得已满足的模型，检查蕴含文字、原假设、强化前缀和不存在的变量。任何一个不符都不得命中。随后在相同会话提出互相矛盾的要求，必须重新得出 UNSAT。


## 并发会话

`shared_projection_isolates_assumptions_and_private_learning` 让四个线程引用同一压缩公式，各自建立搜索和复核状态。反复切换首项、第二个文字和自由引脚。每项用 9 个变量的完整枚举确认可满足性，恢复每个模型并验证基础公式及全部假设。再提交一个未登记变量，确认错误不会污染后续不可满足查询。


## 局部逻辑锥缓存

`cut_cache_preserves_polarity_and_shared_leaves` 生成多份重编号的分配律等式、反相目标和改变共享输入的非等价变体。逐一确认故障目标仍可满足，再对全部原始信号与简化代表的差异析取做独立 SAT 及 RUP 检查。


## 稀疏投影与分支偏好

`projected_successors_keep_signs_and_never_prove_from_blocks` 在最大编号 60,000 的公式中加入同义位、互补位和重复投影。验证 64 个后继各出现一次，逐个满足原公式。再加入与等值关系矛盾的两个单位，要求未阻塞复核返回零个后继。`phase_hint_is_never_a_constraint` 切换模型偏好后提交相反假设和矛盾假设，分别要求可满足和不可满足。


## 短子句检查

`tests/rust/test_incremental.rs` 新增 `short_clauses_preserve_signs_repetitions_and_order`。在三个变量的正负文字中选择带重复的有序三元组，配合二文字和单位子句，对每个三元组轮换三次。每次求解对照独立枚举的八种赋值，未决视为失败。覆盖短子句排序、重复文字和互补文字的回退路径及 RUP 复核。


## 并行锥和超时恢复

`tests/rust/test_incremental.rs` 中 `concurrent_projections_keep_independent_hypotheses` 将同一门表借给多个查询线程，逐项检查相反极性下的模型和不可满足证明。`expired_assumptions_do_not_change_the_next_result` 先提交已到期的查询，再用同一会话验证矛盾和有解条件，避免把预算耗尽缓存为证明。


## 跨逻辑锥的独立性

`tests/rust/test_incremental.rs` 的 `consecutive_cuts_reuse_allocations_but_no_assumptions_or_proofs` 在同一缓冲区中交替使用大、小变量域。每次先取得并独立复核不可满足证明，再去掉关键条件，旧证明必须验证失败且新公式必须能给出满足模型。另测试直接矛盾的单位子句和已过期预算。该测试覆盖从大变量域缩小后再次扩大的情形。


## 字级证明与分组求解

`tests/rust/test_incremental.rs` 中 `word_certificates_preserve_width_sign_and_partial_products` 在 4、8、16 位逐个构造加法、减法、乘法。正常值应满足对应恒等式，翻转最高位后必须失败。另将取反和扩展的符号位按实际位宽加入乘积，检验同一语义文字在多个位权中的贡献。

`sat_groups_must_replay_a_late_difference_and_expiry_is_open` 把可用分配律证明的位分散到 177 位输出，覆盖多于 16 组的增量路径。在最后一位接入真实差异并重放具体模型。对已过期的同一类查询要求返回未决，不能利用旧的不可满足结果。


## 投影、有效性和计数界的内部测试

`dense_projection_preserves_every_original_clause_and_pin` 比对连续存储和普通子句的求解结果，核对每个可满足模型能回到给定引脚与原始子句，覆盖自由输入和不可满足分支。`selected_validity_equals_the_full_two_rail_definition` 对选通后的零、一轨构造完整定义性表达式，检验采用缓存时不能出现反例。

`histogram_bound_needs_initialization_and_the_actual_recurrence` 生成小规模的实际计数、累加和提取操作，直接调用不变量检查。正常递推应得到地址界。缺失清零、计数加二、改变相邻桶递推都须拒绝该界。真实排序器的四次负向修改独立保存在 故障记录 中。


`ordered_stack_requires_actual_transition_closure_and_one_writer` 构造四节点打包数组和保持更新的单进程，验证归纳候选能通过。向同一目标添加另一写者后必须拒绝。将栈指针的两种后继记录同时改成 7，即使两种记录相互一致，仍会破坏容量 4 的闭包，因此也必须拒绝。

## 采样与补充归纳测试

`folded_observations_retain_every_polarity_and_tail` 用逐位枚举作为独立对照，覆盖空区间、127、128、129 及 259 个样本字。`frozen_replay_survives_graph_extension` 在图追加新门后，对先前快照的取反与异或枚举 16 种输入。`output_induction_cannot_assume_equality_of_dropped_flops` 构造一个内部更新不一致但输出恒定的机器，然后让输出依赖未保留状态、反相、未定义、违反有效性前提或使能被改坏。所有破坏条件均须拒绝常量证明。

## 归纳和分解回归

`internal_cofactors_respect_drivers_and_replay_original_inputs` 用两个有依赖的选择器构造不可能的反例，再逐个要求四个可行编码给出真实主输入。倒序给出两个内部节点也必须满足拓扑约束。重复位和带负号的编号应报错，期限耗尽必须返回未决。

`separate_right_child_check_preserves_the_active_stack` 在独立的右孩子检查阶段保持有效节点，并注入破坏指针的更新，检查读点约束。`histogram_bound_needs_initialization_and_the_actual_recurrence` 补充前瞻式更新，对比正确递推、清空缺失、错误计数和错误累加。只有满足实际后继条件时才能导出地址界。真实规模的单侧输出、选择器和算术故障见专项负例。

## 逻辑约化的正负例

`signed_parity_cancellation_preserves_guarded_differences` 在共同输入位于不同位置、完全不共享、边取反以及嵌套与门使能的情况下，对六个主输入的 64 种赋值和两侧的四种符号组合穷举。先在原图直接求两端真值，再与约化差异逐项比较。

`reference_reduction_replays_rare_models_under_the_guard` 构造由 1,040 个输入合取的罕见事件。第一位为假时必须证明不可达。第一位为真时必须返回所有输入确实为真的原图模型。仿真未看到事件不能据此判定等价，未决也不能通过断言。

## 观察表的分配与回退

`watch_list_moves_keep_every_live_entry_across_growth_and_reset` 在六种大小之间交替，逐轮追加并移动 4,096 个条目。移动目标的分配可以改变整个数据区的地址。用独立的嵌套向量执行同样的尾项交换，逐段核对可见内容和顺序。变小再变大时旧范围不得重新出现。

`independent_unit_scan_matches_watch_replay_after_rollbacks` 为不同变量数生成每行无重复变量的子句。每次临时推论都在全新赋值上用朴素算法扫描所有子句，直到单位传播稳定或冲突。将两个文字不同极性的推论结果与持续复用的实际 RUP 复核器逐项比较，覆盖可推导与不可推导、相反假设以及多次重启。扫描器不使用任何求解器观察表或其传播实现。

## 归纳模板与分区的测试边界

全保持夹具的寄存器在功能上不可区分。测试首先要求生产入口 `ordered_tree` 拒绝这种歧义。`tree_fixture` 单独给出已知的角色次序，仍经过 `Transition::read` 和 `check_tree`，检查原有的栈界、写入冲突、错误子指针与归纳守卫。它不计作生产入口命中。真实设计的成功识别、改名不变性和故障拒绝由 [外部进程测试](../benchmark/test_induction_roles.md) 验证。`reference` 的稀有事件夹具不含寄存器，传入空的后继表。
