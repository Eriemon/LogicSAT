# tests/rust/test_equivalence.rs

## 单反例、分区与时序回归

| 测试 | 设计与断言 |
|---|---|
| `shortest_fifo_witness_survives_reconvergence_and_eliminates_noise` | 比较深度 6、10、20 及同时读写后恢复相等的尾部。要求仅打印到第 6 帧，首差同时列出 full 和 level。使用分区及隐藏输出两种方式。限制首次写入并强制非零数据时必须延迟到第 7 帧且保留该值。 |
| `falling_clock_data_and_reset_are_distinct_from_the_transition_event` | 构造下降沿、低有效复位且时钟参与数据表达式的寄存器。检查第 0 帧复位、实际采样值与有效沿，约束数据电平后应只有有界结论。 |
| `shortest_property_respects_skip_unknowns_and_whole_horizon_guards` | 分别检查跳过两帧、第二帧强制 X、尾帧假设矛盾与完整的三种失败投影。矛盾不得被缩短操作删除。 |
| `binary_deletions_preserve_the_complete_witness_and_fixed_bits` | 用后一个位的清零使前一个位可删除，检查迭代至稳定并保留强制高位。 |
| `shortest_witness_crosses_search_windows_and_preserves_future_constraints` | 在 40 帧窗中把唯一写入固定到多个扩窗边界附近，分别要求第 8、9、11、16、17、27、33、40 帧首次失败。加上全零对照以及第 2 帧状态对第 1 帧输入的反向限制，检查不能丢掉将来的约束。 |

`run` 在服务器临时目录写入每个测试声明的短输入，通过 Cargo 给出的绝对路径启动本次构建的二进制。清空环境和工具搜索路径，独立提供标准输入，确认退出码和协议内容。只移除本次创建的临时文件。测试不引用历史程序、样本结论或其他语言实现。

| 测试 | 目的及判据 |
| --- | --- |
| `dimacs_models_and_independent_replay` | 枚举四个二元子句的 16 种组合。逐个模型核对没有命中被排除的赋值，对冲突公式复核证明并拒绝伪造的空子句 |
| `compare_modes_for_undefined_literal` | 分开核对默认二态、接受未知输入、只允许确定输入的三种判定 |
| `whole_model_constraints_and_enumeration` | 穷举两个二位加数，逐项检查三位和、模型去重、有条件性质和矛盾约束 |
| `bytes_and_proof_bind_to_rtl` | 分别从 RTL 和 DIMACS 重建并核验同一证明。将与门换成或门后必须拒绝 |
| `limited_proof_is_never_promoted` | 深度一只报告有限结论，第二个采样点出现差异。另对固定输入验证归纳 |
| `truncation_never_restores_lost_carry` | 保留中间截断，核对进位丢失的具体模型及失败退出码 |
| `renamed_state_still_needs_transition_closure` | 验证取反编码，故意破坏后继关系后不能通过归纳 |
| `assertions_use_declared_assumptions` | 比较启用假设前后的断言结果 |
| `eqy_checks_every_selected_output_and_rejects_unhandled_rules` | 端口改名与输出分组，改坏一位应失败，未知引擎必须拒绝 |
| `script_assumptions_and_undefined_query` | 通过原生脚本入口证明约束结果，检查 X 输出和三值输入枚举 |
| `larger_width_keeps_independent_product_columns` | 比较直接乘加和分行累加。少一行时必须返回反例 |
| `storage_invariant_checks_write_enable_not_only_data` | 双写口的两侧数据相同，翻转使能后不得通过 |
| `certificate_deletions_and_ordered_hints` | DRUP 转 LRAT，拒绝缺失提示、删除关键子句、越界文字及尾随步骤 |
| `parameter_override_changes_the_child_width` | 参数覆盖使子实例扩到五位。检查高位保留和缺失模块拒绝 |
| `multi_event_requires_matching_edges` | 核对不同触发边沿必须匹配 |
| `divisor_branch_and_intermediate_digit_are_both_obligations` | 验证余数递推与商余运算，并分别注入除零、商位和余数错误 |
| `finite_state_proof_rejects_wrong_explicit_encoding` | 在实际访问的状态上检查正确和错误的 EQY 重编码表 |
| `offset_select_and_macros_are_context_sensitive` | 带偏移的位选、带参数宏与头文件缺失 |
| `zero_delay_cycle_and_overlapping_drivers_do_not_prove` | 拒绝组合环和重叠状态写，允许不重叠位同时更新 |
| `signed_cast_extends_before_addition` | 检查两个显式有符号转换先扩展再相加 |
| `eqy_unknowns_are_directional` | 交换含 X 的两侧分别检查匹配方向。候选侧同一未定线的两次引用必须共享取值 |
| `the_base_case_cannot_be_skipped` | 用 `-maxsteps` 限定归纳深度，捕获初态错误。加入两帧前缀后检查结论从指定位置开始 |
| `formal_lifetimes_and_initial_frame` | 固定符号跨帧相同，逐拍符号可变，初始帧标志只在首帧生效 |
| `reruns_and_x_projection_match_the_reference` | 核对首次模型与后续枚举、投影去重、未知位扩展、逐步定义性覆盖、成功与失败退出码和不存在的求解器 |
| `base_and_step_have_distinct_outcomes` | 区分有限基本情形、独立归纳步、附假设的归纳，拒绝在归纳时枚举模型 |
| `solver_domain_and_explicit_blackbox` | 两种除零排除写法都使强制零分母的查询无解，显式黑盒只在指定抽象时允许两种输出 |
| `pads_keep_drive_enable_and_released_input` | 释放总线时读取外部位，驱动时核对本地值和输出使能 |
| `wildcard_match_capture_and_strategy_order` | 比较命名正则与通配捕获改名、按位分区、跳过空策略、并行执行及禁用全部有效策略时的失败 |
| `selectors_and_timestep_precedence` | 只覆盖当前帧的低两位，核对同宽信号比较、切片显示和越界拒绝 |
| `full_case_fallthrough_and_directional_shift` | 检查显式有符号右移的符号填充和未命中分支的四位 X |
| `typed_cells_and_no_implicit_ip_cut` | 接受限定的 ODDR 参数，拒绝错误配置以及在 SAT 或无 MIG 设计中指定 MIG 边界 |
| `floating_wire_is_not_a_proof` | 无驱动 wire 允许在读入模式被观察，但双侧源文件相同也不能据此取得等价结论 |
| `initial_transition_and_steady_state_are_both_checked` | 用初始标志控制更新，反例出现在第二帧。反向控制的双设计在第三帧才出现差异。任意边界和关系归纳必须拒绝错误等价 |
| `inconclusive_induction_does_not_falsify` | 两位计数器第一步未闭合，`-falsify` 不能成功。放宽深度后必须返回第三帧的具体反例 |
| `partition_names_cannot_hide_split_outputs` | 命名为另一输出的位名，两次分别翻转两个输出，要求两次均检测到差异 |
| `projected_state_needs_both_base_and_step` | 取反存储的实现应闭合，单独破坏初态或转移函数必须失败 |
| `array_queries_preserve_declared_direction` | 验证非零起点、升降序、二维数组、部分下标和总位数。错误的位数必须产生反例，维度越界报错 |
| `sampled_assertions_and_module_selection` | 在同一脚本选择多个顶层，核对同步断言在时钟后可见、初态错误、连续查询和缺少选择的拒绝路径 |
| `exposed_nets_are_part_of_the_miter` | 两个模块的外部输出均为零，只有共享内部寄存器不同。暴露内部信号后必须返回反例，未暴露时只报告有限输出相同 |
| `formal_state_conversion_and_inline_source_boundaries` | 先验证未知初态可满足，再验证强制确定形式量后的未知要求无解。错误的转换数量及缺少终止标识均拒绝 |
| `internal_flip_flop_and_reset_of_script_design` | 重置脚本后复用同名模块。检查内部下降沿 DFF 的初态、第二帧输出和多位 DFF 引脚的拒绝路径 |
| `blif_checks_truth_tables_and_independent_cones` | 从三输入表达式生成 LUT，另用自行构造的两级网络检查等价。改动真值表、调换输入、缺失端口、重复驱动和错误格式都不得通过 |
| `blif_checks_hidden_updates_and_event_polarity` | 翻转不影响当前输出的隐藏寄存器更新，改变事件极性，检查无驱动线显式暴露和非法端口的拒绝路径 |
| `unknown_relations_keep_the_output_width` | 32 位输入带未知值时，关系运算输出一位 X |
| `internal_latch_reset_precedes_transparency` | 锁存器复位时置一，关闭后保持，再打开后传递数据 |
| `exposed_dff_checks_next_value_and_edge` | 反相时钟配反向边沿应通过。改变数据或只翻转极性时分别给出差异和建模拒绝 |
| `identical_branch_writes_replace_the_prior_word` | 分支前设置默认值，两臂写同一个位段时保留共同新值，同时测试 case 多分支和时钟非阻塞更新 |
| `continuation_replays_proofs_and_rejects_a_stale_result` | 新建配置和任务，确认续跑复核旧证明、指定分区失效、损坏证书重新求解、修改 RTL 后重新检出差异，且不覆盖无标记目录 |
| `eqy_does_not_resolve_unknown_case_to_default` | 参考侧选择器未知时保留所有可能结果。检查标准输入作业和实际使用的原生后端 |
| `shared_mux_guards_preserve_inverted_differences` | 验证反相边的共用使能与选择条件化简，再改坏一臂，要求反例命中实际错误路径 |
| `spliced_connections_are_verified_against_the_copy` | 复制模块后拆分切片和拼接，输出与原模块相同。重复目标名称时必须报错 |
| `state_relation_compares_every_memory_write` | 在同一初态下检查等价写条件，再分别破坏使能、地址和数据，确认归纳不误报 |
| `unknown_selector_checks_complete_binary_coverage` | 四个编码全部覆盖时允许未知选择器，删除其中一个编码后拒绝未完全驱动的输出 |

小型测试用于检查语义与防止回归。大样本的逐项回执单独保存在本地收回的验证结果中。

## 组合全集和优化回归

| 测试 | 核对内容 |
| --- | --- |
| `combinational_nonblocking_only_converts_final_writes` | 检查分支尾部加法和进位，保留先非阻塞写后读取的拒绝路径 |
| `unsigned_constant_division_matches_integer_arithmetic` | 16 个常量除数各遍历所有 256 个被除数，检查商余和唯一性，另查高位为 1 的 64 位除数与未知量 |
| `mod_arithmetic_cannot_move_through_a_truncation` | 同宽加减重排与截断后再扩宽的反例 |
| `control_partition_requires_every_arm` | 逐控制值消除差异，单独改坏一支时求得具体选择输入 |
| `fminit_respects_z_width_clock_and_tail` | 有效位掩码、同拍边沿、尾值保持、假设的启用与取消 |
| `reset_enable_priority_and_bit_mapping` | 同步复位与使能的两种优先级，三位字映射和错误宽度拒绝 |
| `parallel_mux_checks_one_hot_and_word_order` | 选择位与数据段顺序、多位同时有效、无消费者的断言使能、强制检查以及首帧豁免 |
| `sparse_formula_preserves_external_variable_numbers` | 将稀疏编号的模型和无解证明映射回原始 DIMACS，在错误公式上拒绝原证明 |
| `share_requires_mutual_exclusion_and_preserves_both_outputs` | 互斥时允许共享，重叠时必须保留两个运算单元，并校验两个输出 |
| `control_cone_must_include_nonzero_and_zero_cases` | 零条件下的单独错误不能漏检 |
| `converted_clock_uses_prior_data_and_reset_history` | 上升沿使用前拍数据，同拍复位释放不能覆盖历史复位 |
| `mapped_clocks_keep_both_edge_polarities` | 保存与导入映射前后版本，核对两种极性、错误的单元数量和有限比较 |
| `modular_scaling_keeps_nested_word_weights` | 同位宽常量乘加及相邻错误系数，防止乘法简化使状态等价性证明退化 |


`rup_propagates_permanent_units_and_rejects_forged_steps` 分别构造永久单位、重复文字、无效添加、删除后失效的矛盾和三元子句的全部极性排列，要求拒绝截断、越界和空子句之后的追加。`fst_round_trip_checks_the_signal_and_the_time_window` 在独立目录写入真实 FST，从 20 至 40 ns 回放五个采样点，再改变计数步长并请求错误作用域。`eqy_late_port_declarations_and_unmatched_private_registers` 验证迟到的端口方向、单独存储声明、被优化掉的状态以及逻辑改变后的反例。依赖工具查询路径为空。


`eqy_written_state_matches_the_synchronous_primitive_netlist` 检查共享的 `[script]` 写回条件，用独立封装驱动 LUT2、BUFG 与 FDRE，再翻转 LUT INIT 中一项并要求重放后输出反例。`eqy_private_async_register_is_a_partition_witness_only` 验证独立异步寄存器不被消除，主时钟有效且复位已释放。输出必须标明分区范围及未检查可达性。


`watched_search_matches_enumeration_and_replays_learned_clauses` 用固定种子的 96 份小公式检查传播、监视位移动、重复文字和单位，穷举判定可满足性。SAT 时检查模型编号并逐句代入，UNSAT 时把整份学习证明送回独立复核入口。`shared_write_proof_preserves_every_destination_enable` 比较四行寄存器文件的地址写入和逐行译码，要求识别 16 个共享写入位，再分别改变一行地址和数据检查反例。


`signed_division_negative_literals_and_zero_follow_sat` 穷举两个四位有符号操作数的 256 种组合，检查负数、最小负数、除零与扩展。`yosys_signal_lists_and_partial_initialization` 验证拼接顺序、命名选择和按位初态覆盖。`internal_alu_sop_and_sequential_cells_use_real_inputs` 检查 ALU 的和、异或及进位、积项和全局时钟下的形式初态。`native_eqy_partition_commands_do_not_execute_shell_text` 区分分区查看和实际证明，并检查未知命令被拒绝。

`rtlil_uses_name_table_and_constant_data_pin` 回读名称表和带初值触发器，拒绝缺失的句柄。`asynchronous_reset_has_immediate_visible_value_and_stored_response` 分别检查复位断言和释放后的存储值。`functional_library_uses_the_supplied_table_and_logic` 用最小工艺库检查正常连接、反相输出和损坏的状态表。


## 采样边界与 RTLIL 回归

- `sat_clock_data_is_not_an_implicit_constraint` 让时钟同时参与输出计算，要求恒高候选产生反例。额外把时钟电平固定为低，检查寄存器仍按 SAT 步进，输出数据仍为低。
- `unsized_unknown_literal_fills_wide_state` 把无位宽和显式 32 位的 X 分别放入 36 位目标，检查高四位的差别。
- `clock_conversion_samples_feedback_enable_and_simultaneous_edges` 在门控上升沿和另一个下降沿同时发生时检验旧 Q、前一步 D 和后续保持。`sampled_assertion_uses_prior_enable_and_prior_predicate` 在边沿改变谓词和使能，区分前一步采样与当前电平。
- `rtlil_switch_inherits_hold_and_honors_reset` 读取嵌套选择、保持和异步复位，复位事件与条件不匹配时必须拒绝。`rtlil_case_with_signal_and_scattered_writes` 用信号作为比较项，覆盖字的两端，检验中间位保持并拒绝超范围切片。
- `rtlil_synchronous_write_preserves_disabled_lanes` 从已知内容出发，在写掩码下更新同一行的部分位，同时拒绝不支持的异步写。`rtlil_registered_read_reset_priorities` 在使能关闭时分别验证优先同步复位、受使能控制的同步复位和立即有效的异步复位，再读出原来的存储值。
- `rtlil_parallel_case_conflict_is_not_priority` 对同一组数据分别启用与关闭并行属性。单选时得到确定值，多选时并行版本得到未知位，普通版本保持第一项优先。


## 状态转换和 RTLIL 操作

`rtlil_latch_feedback_tracks_then_holds_and_resets` 在两种时钟处理下分别读入 RTL 和显式反馈过程。检查初值、使能透明、关闭保存、复位压过使能及释放保持。`check_union_of_edges_uses_previous_enable_and_data` 在触发向量的两个方向上分别制造事件，再检查双事件、无事件和禁用时的断言。

`same_process_disjoint_updates_keep_their_own_edges` 检查一个进程的不同目的更新保留各自的采样边沿。把两条更新改到同一位时必须失败。`disjoint_bus_writers_sample_prior_data_and_reject_overlap` 把两个不同的时钟进程接到同一总线的高低位，检查初值、各自的采样点和复位，故意重叠位段验证诊断。

`packed_write_and_read_use_shared_wide_port_base` 把两个四位段串接成八位端口，分别检查同步和异步写以及禁写位的保留。首段延续或逆向优先必须失败。`asynchronous_load_and_clock_priority_are_observable` 改变异步加载和复位条件，核对显式采样保持与隐式步进更新在第四帧的差别。

`named_selection_uses_declaration_order_and_set_operations` 用同一个四位约束比较通配、反向列出端口、交集、差集和复制后求并。加入缺少操作数的负例。`rtlil_constants_and_concatenated_case_match_sat_rails` 以两位拼接作为选择项，比较截断后的有符号记号与直接连接的四种特殊位。


## 对象、反馈和混合写口

- `rtlil_selection_crosses_aliases_and_respects_direction` 同时核对属性、参数、存储器、进程、别名与两种方向的锥。只允许进入 A 引脚时无法从输出穿过单元，同时允许 A 与 Y 时能到达相应输入。`rtlil_private_selection_uses_twine_names` 检查私有对象按名称表列出。
- `combinational_feedback_requires_a_unique_solution` 检查互相引用的逻辑、从零迭代会振荡但实际解唯一的方程，以及多解和无解的反例。`nested_mux_feedback_preserves_last_latch_value` 重放两个串联选择器写入后持续保持的三拍轨迹。
- `complementary_latches_follow_write_priority` 核对相反相位、互相读取和多次写入。`feedback_preserves_unknown_data_under_defined_phase` 在相位和使能明确时让数据含 X，检查两级寄存器的未知位得以保留。
- `mixed_clocked_and_async_writes_observe_pass_order` 使用同一个打包存储器及相同激励比较变换次序。`source_memory_port_order_controls_simultaneous_writes` 交换两个源进程的声明顺序，检查冲突拍以及下一拍。


## 随机选择、重建和复杂写入

随机测试覆盖固定序列的首批结果、零抽样、超量抽样、进程与存储器排除及空栈诊断。对象测试保存旧集合，依次核对 `proc`、清理、层次展开和位映射后的对象数、失效成员及可达端口。综合测试在重建后选择输入并执行一真一假的输出证明。

动态写测试同时改变行和位段位置，检查两个位选方向、低位越界、禁写位保持和下一拍。二维数组测试以枚举控制、循环初始化、定宽转换和交错读写组成九步轨迹。自动顶层测试区分单一根和多个根，并把导出的网表交给另一个进程复核。


## CVDP 相关的公开最小回归

`tests/rust/test_equivalence.rs` 使用独立的短 RTL 输入，不依赖私有候选或外部软件。`driver_claims_respect_static_paths_and_independent_owners` 同时检查时序与组合重叠、两个子模块输出冲突、初值与连续驱动冲突、静态位段分离和缺失存储行在 SAT 与 BLIF 入口的表现。

`elaborated_names_do_not_capture_unrelated_scopes` 检查父子名字隔离、隐式端口和禁止隐式网络，并验证两种顶层选择策略。`generated_scope_and_packed_stride_preserve_bit_order` 使用非零生成起点和二维打包输入，对照直接连线并反转排列作为错误样本。`tasks_capture_inputs_and_function_reads_use_the_current_frame` 覆盖任务按值传参、跨帧自由信号和有符号返回扩展。`partial_selection_and_latch_are_observable` 同时观察越界的 X 位以及保持输出与普通组合输出。`ambiguity_requires_two_stable_valuations` 要求两种稳定解与恒无解输出不同诊断。


## 策略、过程与源文件回归

`tests/rust/test_equivalence.rs` 中 `retained_memory_must_have_an_applicable_strategy` 对两种不适用策略要求非零配置错误。双方完成映射后检查相等和错误写入。`eqy_accepts_only_literal_sleep_without_a_shell` 覆盖合法零延迟及额外参数、负数和其他命令的拒绝。`held_word_is_visible_to_downstream_parity` 比较同过程和分离过程的校验，反转数据来源验证故障检测，再分别检查直接保持、条件表达式保持和 `always_comb` 反馈。

`unpacked_word_pins_keep_indices_and_reject_input_writes` 使用方向相反且非零起点的数组，检查回读、错误映射和输入写入。`hierarchical_pin_binding_does_not_create_a_free_net` 验证跨实例成员、缺失成员和局部隐式线网。`function_return_and_unsigned_subtraction_loop` 将 256 个输入逐个与数学余数比较，并拒绝不同减量。`signed_based_values_allow_whitespace_and_macro_digits` 检查宏替换与大小写及负号位置。`nested_generate_labels_bind_the_selected_branch` 只允许访问已展开的具名臂。


## 位宽、跨行寻址和异步控制

`tests/rust/test_equivalence.rs` 使用不依赖私有数据的回归。`signed_unpacked_words_retain_their_type_until_bit_selection` 对比带符号数组和等价直连，移除 signed 后必须给出反例。`mixed_signed_context_reaches_nested_operands_but_stops_at_casts` 检查混合加乘、分支、算术右移和显式转换边界。`untyped_thresholds_and_explicit_scalar_parameters_have_different_types` 检查阈值正负号、显式无符号和标量位数。

`ascending_ranges_and_clipped_part_selects_use_physical_bit_order` 观察越界 X 的准确位置，并区分未用高位和真正读到的无驱动位。`matrix_reset_and_linearized_column_arithmetic_agree` 验证循环复位、线性寻址写入和读出，删掉一列复位后必须拒绝。`parameter_reset_and_internal_reset_remain_visible` 同时验证比较参数的外部复位和内部组合复位，反转敏感极性后要求阻断验证。


## 独立网表、零初态与标签

`tests/rust/test_equivalence.rs` 增加五个命令行回归，仍从隔离目录调用正式产品，测试进程不借助其他求解器。

- `independent_json_checks_every_edge_and_state_bit` 用单个 DFF 同时覆盖相同转移、改变 D 端、反转时钟、丢失 Q 端及未知 D 端。五种输出状态分别断言，避免仅依赖成功码。
- `statement_labels_retain_the_named_process_and_conflicting_drivers` 让带标签过程计算直通逻辑，再增加相反的第二个写者，确认语法扩展保留原有冲突检查。
- `explicit_zero_initialization_does_not_hide_a_reachable_counterexample` 先让两侧只在保持为 1 的高位上存在单步差异。默认模式必须找到差异，零初态可用自保持不变量证明。把参考高位强制写 1 后，零初态也必须报告差异。
- `independent_word_cones_check_signed_multipliers_and_high_bits` 比较两个四位有符号量形成的八位积，再只清除参考端一个符号参数。正确版本需有乘积核对计数，故障版本需要单步反例。
- `invalid_json_or_unmapped_drivers_are_not_proofs` 使用缺少输出驱动和截断输入，要求返回读入诊断。


### 未知值反向测试

`unknown_or_high_impedance_payloads_never_prove_zero` 让独立参考恒为零。直接 X、直接 Z 和两种条件分支中的 X 或 Z 必须返回 `RTL_UNDEFINED`。输入自身异或必须能证明为零。这样既覆盖误把未知载荷当零的问题，也防止用一律拒绝来通过测试。


## 独立网表的四类反例

- `reset_proof_checks_both_polarity_and_initial_transition` 比较相同的两侧输入。普通初态与共同全零初态都会产生差异，正确的高有效复位可闭合。将参考复位数据改坏后，同一命令必须检出差异。额外检查端口不存在和非法电平的拒绝路径。
- `bidirectional_equivalence_checks_the_enable_and_external_sample` 用一个三态驱动和一个回读端检查有效输出与高阻时的外部值。分别更改选通、驱动数据及回读来源，均须返回单步差异。
- `asynchronous_control_data_changes_are_not_clock_edges` 以数据和装载的组合生成异步置位、清除，和直接对装载沿采样的过程比较。持续装载时若数据改变，两侧可以不同。
- `array_directions_and_high_index_bits_are_checked_before_cutting` 用三位地址访问四个字，检查高位越界及未知位。即使数组的选中数据相同，也不能通过截短索引给出确定值。

## 约束输入和复位重放

`constant_stimulus_respects_time_overrides_slices_and_unset` 用两位输出检查三拍全程常量与中间一拍覆盖，另测位段覆盖和撤销后的独立赋值。固定为已知的端口和 `-set-any-undef` 冲突时，结果必须不可满足。`reset_trace_preserves_held_unknowns_and_rejects_data_dependent_loads` 对比两个异步复位寄存器，第一拍一个清零、另一个保持未知，第二拍读取有效数据。复位数据依赖输入时以及试图将部分复位当作完整性质证明起点时均须拒绝。

## 组合自触发和条件除法

`self_sensitive_nba_never_certifies_a_synthesized_fixed_point` 构造先写默认值、读取该值再非阻塞写回的组合过程。即使等价检查化成输出等于输入，也必须返回未决。去掉自读后组合证明可通过。另检查子实例的层次名称，以及时钟有效沿的正常过程不触发该诊断。

`constant_dividend_matching_preserves_undefined_and_different_inputs` 分别在除法参考输入引入 X、使用一致输入、改坏高位选择。原未定义支路必须保持非成功，相同输入应通过，错误高位必须检出单步差异。另以 D0261 的普通、折叠和地址保护参考分别测试费用位、除数和地址修改。

## 条件读口和乘法尾位

`variable_product_sharing_checks_the_tail_and_unknown_inputs` 将两个嵌套选择与控制端合取的选择器分别接入同一类 17 位乘法，要求命中操作数验证路径并得到组合全输入证明。再只改动被选字的最高位。四个低位分组相等，最后一个独立位必须保留真实差异，要求输出 `STEP_DIFFERENCE`。把相同位置改为 X 时必须拒绝无条件证明。见 Debug 与 Release 逐项输出。

## 并发故障断言的模型约束

`variable_product_sharing_checks_the_tail_and_unknown_inputs` 在检查 `STEP_DIFFERENCE` 时保留完整输出，随后解析模型中的 `i_s_0`、`i_u_0`、`i_b_0`、`i_a_16` 和 `i_a_0`。最高位改接第 0 位仅在两个选择条件有效、乘数为奇数且输入相应两位不同时可见。测试必须同时满足这些条件。原来的正确乘积与未知高位测试仍各自执行。服务器另将 61 个并发模型代入两个整数表达式，逐个验证低 17 位结果恰好只差最高位。

## 复杂 RTL 组合与时序回归

`combinational_datapaths_reject_local_faults` 与 `sequential_datapaths_prove_and_expose_the_first_bad_frame` 在 `tests/rust/test_equivalence.rs` 中使用 `include_str!` 读取 `tests/complex_rtl/test_gold.sv` 和 `test_gate.sv`。两侧文件经原有 `run` 放入隔离目录，候选端使用 `-DINJECT_FAULT=1` 开启对应故障。组合正例要求 EQUIVALENT，故障必须含具体反例及不同的输出。时序正例要求复位后归纳成立。对故障先检查少一帧的前缀，必须明确为有限步相同。再检查 CRC、流水线、RAM、FIFO 在第 2、4、2、6 帧的指定输出确实不同。任何未决或前端报错都不能充当反例。
