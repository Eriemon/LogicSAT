# 从生产冲突分析到可达证书状态

## 与完整分析循环的接口

`production_pick` 两种返回都新增对静态字段的逐项相等检查，涵盖学习缓冲区、相位、数据库、两组监视表、值、原因、层号、顺序、轨迹、消费位置和深度。由 `reason_exact` 投影得到这些等式，保留原有活动度、标记、低层尾部、支点和计数条件。`tests/lean/test_analysis.lean` 以此建立 [完整分析循环的条件式精化](test_analysis.md)。本轮检查目录为 `results/solver-verification/repair/certification/verified`，原有记录保留作历史对照。

[Lean 源文件](../../../tests/lean/test_reachability.lean)导入 [test_cdcl_chain](test_cdcl_chain.md)。`Reachable` 中的结论分为生产函数的直接定理、证书执行关系的归纳定理，以及独立的整数和布尔运算定理。三种结论的前提不能互换。

## 生产函数

`view` 把活动度、标记、学习行和同层计数投影到 `Cut`。`addLit` 按原顺序跳过支点、根层文字和重复变量，其他文字更新活动度与标记，同层加计数，低层写入学习行。`reason_step` 检查 Aeneas 循环体，`cut_sizes` 提供长度界，`reason_loop` 对已消费前缀归纳，`reason_exact` 利用生产行偏移接上 `sat.Search.add_reason`。对活动度只要求指定的纯函数调用顺序，未使用浮点加法结合律。

`production_pick` 直接检查 `sat.Search.analyze_loop0.body`。输入要求行界有效、访问下标有效、计数和最高层活动集合大小一致，且决策位置之后、游标之前的变量均有原因。由活动位置不重复可知，多于一个活动变量时最晚位置严格晚于决策位置。停止分支不读决策的原因。继续分支返回实际行号、递减计数及新游标。两条路径的学习行、分数更新、清掉支点的标记均与模型一致。该步没有假设下一次循环也满足这些条件。[完整分析循环](test_analysis.md)已给出最小化和分析函数的条件式证明，仍须从所有生产入口导出计数不变量并构造实际归结证书。

`Cache` 从任一初始监视头建立缓存关系，允许子句排列后沿用旧缓存或换成此前的头文字。`cache_member` 保证旧缓存仍属子句。`cache_transition` 用生产 `inspect_watch` 的交换及动作证明两头与缓存关系。`stored` 通过 `w.id` 索引两处实际偏移、检查边界并比较切片。`blocked_satisfied` 证明在槽位和该缓存关系成立时，阻塞捷径指向已满足的实际行并前进一格。装桶、迁移与增量重用对所有物理槽位建立关系仍未证明。原有 `Ready` 和 `queue_drain` 保持原结论。

## 证书执行中的不变量

`unit_forced` 由原因行和旧赋值推出新文字。`step_refuted`、`path_refuted` 和 `published_refuted` 证明归结、低层消解与学习行重排保持冲突行在当前赋值下全假。`record_respects` 说明写入正确符号后的赋值仍与模型相容。`Prefix` 记录当前前缀各次赋值当时的数据库。`prefix_depth`、`prefix_safe` 和 `root_unsat` 分别处理层数、与保留决策相容的模型及零层冲突。`clean_slots` 与 `undo_exact` 证明写入未赋值槽再清空会恢复整个条目，包括层号、原因和轨迹序号。

`Stack` 保留前缀的构造历史，`stack_prefix` 将它投影到 `Prefix`。`Execution` 仅使用 `checkPush`、`accept` 和弹出最后一个条目定义可达性。它不假设弹出后的数组恰好正确。`all_prefixes` 对任意有限次赋值、学习和弹出归纳，从 `undo_exact` 得到旧数组。`execution_safe` 由此同时给出数据库模型等价、层号等于决策数、空槽完整和赋值的模型相容性。该关系允许多次连续弹出和中间插入学习行，没有把实际堆中传播头、重启计时、超时和增量假设加入状态。

`normal_same` 处理去重和重排，`empty_unsat` 与 `opposite_unsat` 处理初始化失败。`Prepared` 表达删除重言式并保留其余各行的文字集合。`prepared_models` 用非零文字的正负完备性证明模型不变。`raw_conflict` 将它接到任意证书执行的根层冲突，把不可满足结论传回原始子句。它要求合法非零文字、符号一致且完备的解释、规范化关系和一个确实全假的库行。未证明任意 Rust 或 Rattle 的运行都可投影为这类执行。

## 数值和 RTL

`pack_normal`、`pack_carry`、`pack_grid` 证明规格化尾数、进位和次正规网格均可编码。`significand_limit` 由二进制对数证明最近偶数舍入后至多发生一次进位。`rounded_encoding` 对任意自然数分子与二的幂分母给出唯一的非负 binary64 编码，溢出映射到正无穷。`inf_encoding` 和 `score_encoding` 将此推广到五类参考运算。输入按 `units` 的非负整数语义解释。未将该解释推广到带符号零、负数、NaN 的机器语义，也未从机器指令证明加乘实现。证书检查仍拒绝非有限的实测分数。

`constant_edge` 和 `constant_match` 证明常量位的图边反相和任意长度逐位合取等价于选择量高位补零后与标签相等。覆盖条件对应生产代码的宽度检查。这里没有证明从字符串、宏、语法树到图边的全部转换。

## 复现

在 server_6 的 `results/solver-verification/repair/certification/verified` 使用隔离的 Lean 4.38.0-rc2 和 Aeneas 库。先按[证书检查说明](test_cdcl_chain.md)生成 `test_cdcl_chain.olean`。再运行

```sh
lean -j3 -DwarningAsError=true --root=../tests/lean -o test_reachability.olean ../tests/lean/test_reachability.lean
```

每条定理均有 `#print axioms`。正式日志为 `verified/execution.log`，同目录 `entry.txt` 记录提取副本唯一追加的 Rust 入口。完整的源文件、编译依赖、输入、反向检查和性能边界见[总记录](../../solver-verification.md)。
