# 生产传播队列与学习证书

## 决策闭包、监视顺序和精确最小化

`occurrences` 为每个变量维护出现过的行。初始行和新学习行加入待查列表，每次写入或清除变量后加入受影响的行。无论单个 `PUSH` 还是压缩 `RUN`，每次自由决策前都必须逐行通过 `quiet`。已满足的行可以跳过。否则必须存在至少两个未被赋假的文字。相邻决策之间未涉及的行不变。监视换序只改变排列，无需变更出现列表。`no_unpropagated` 证明在无重复行文字条件下，冲突或单位必然使该行检查失败。出现索引在任意生产路径上的完整性尚未证明。

`revisit` 从实际初始化的排序行开始。检查 `WATCH` 指向的行号、被赋假文字、阻塞文字成员资格及命中状态。命中保留原行。未命中时把假文字放在槽 1，若另一个头未真则寻找首个非假的尾部文字与槽 1 交换。`located` 现在要求按下标找到的文字序列完全相同。`watch_order` 证明每次成功访问都保持多重集合。回放依赖生产探针记录的访问序列，无法由它单独说明任何生产程序都不会遗漏访问。

`initialTail` 按实际行序收集低层非根文字、保留首次出现位置。`PRE` 必须等于断言文字加这一尾部。`removable` 只允许尚未清标的前因，`minimize` 顺序删留并仅在出现新最大层号时交换。保留较长但逻辑等价的行也会被拒绝。`verifyCounts` 将 `SLOT` 与 `PRE` 加归结支点的集合逐项校验，核对容量、互异性和回跳层。`OPPOSE` 早退耗尽当前输入，禁止重复计算。

## 由输入重建赋值和支点

`replayCert` 从 `INIT/INPUT` 读取整个已消费前缀。空行只允许接 `EMPTY`。`OPPOSE` 须有相反符号的两个单位，重复文字按集合处理。成功路径删除重言式并按输入顺序比较 `ROW` 的成员集合及去重结果。初始单位按变量第一次出现的顺序、符号、原因行号和零层深度核对。单位没有入轨前禁止决策。`RUN` 的每一步都执行 `checkPush`，赋值只能写入空槽。非决策赋值必须引用包含该文字且其余文字全假的库行。

`frontier` 由当前轨迹重建逆序同层文字。`legalReason` 还检查前因的轨迹位置早于支点。`matchesRun` 从全假冲突行开始，独立归结后核对生产 `PICK` 的支点、游标、源行、剩余数和停止时刻，再比较约简行与回跳层。`REWIND` 必须正好保留目标层及更低层。`PUBLISHED` 之后必须立即以该行作原因传播断言文字。`verifyCounts` 把增长结果、阈值、重标度槽次序、插入和新增量限制在同一次冲突内。

`#eval` 从检查工作目录的 `../ordered/{rust,rattle}.cert` 与 `.scores` 读取诊断输出。两种提前失败都必须被观察到。每个增量请求、返回和对应的轨迹还须通过 [test_incremental](test_incremental.md) 检查。尚未证明所有生产决策前的完整传播闭包。见[可达前缀定理](test_reachability.md)。

[Lean 源码](../../../tests/lean/test_cdcl_chain.lean) 引入 [上一轮生产函数证明](test_propagation.md)，沿用 `Aeneas.Std.WP.spec`。该规格要求成功返回并满足后置条件。未将出错或发散的执行当成成功。文件分为生产队列的条件式精化、归结检查器的可靠性、位宽及标签选择规则、数值模型和实际记录回放。

## 非空队列

`Trail` 要求消费位置不超过轨迹长度、轨迹没有重复变量，每个已记录变量对应非零赋值。`Grows` 表示旧轨迹是新轨迹的前缀，赋值向量的长度不变，所有旧变量的值不变。`grows_refl`、`grows_trans` 证明这种关系可以跨步骤传递。`trail_bound` 把无重复的轨迹映射到赋值槽下标，证明轨迹长度至多为槽数。`extend_trail` 根据旧槽为空排除重复，证明一次记录后轨迹合法。

1. `Advances` 表示一个桶内扫描保持消费位置及原有赋值，允许在尾部追加。`visited_valid`、`complete_valid` 对上轮二元传播的有序访问归纳。`BinReady` 记录真实跨度、索引、可用容量及非零文字要求。`binary_advance` 将这些结论用于生产函数 `propagate_binary`。
2. `RowSafe` 从连续子句存储的两个偏移读取当前行。`row_fetch` 证明生成的可变区间读取不会越界，且返回满足前两槽与赋值要求的实际行。`Room` 描述当前桶和有效区间，`SlotSafe` 检查当前槽的阻塞项索引，并在需要读行时要求可访问的原因表和层表、对应已假文字以及可能迁移的目标不同桶且可追加。
3. `WindowStep` 为长桶的继续和停止分别规定后状态。`step_prev` 处理仅改动子句存储与监视表的情况。`long_step` 直接展开 `propagate_watches_loop.body`，调用 `inspect_exact`、`move_not_trigger`、`record_exact` 与 `relocate_exact`。命中阻塞项或满足时前进一格，单位时先记录再前进，迁移时保留当前位置并缩短尾端，冲突时立即停下。每次继续都使有效区间长度严格减小。
4. `exposes` 通过检查 Aeneas 的结果类型，将成功的总正确性规格附带到实际返回值。`LongScan` 只由真实循环体的继续边生成。`LongReady` 在访问到的非空区间上要求 `SlotSafe`。`long_drain` 按区间长度递减，证明整个长桶保持 `Advances`。
5. `Ready` 连接赋值读取、事件编号、二元桶及二元传播成功返回后的长桶。`Step` 与 `Progressed` 要求实际取走一个事件，且提前返回必须有冲突号。`advance_queue` 串联两个生产桶函数。`Reach` 只包含生成的队列循环体实际到达的状态。

`queue_drain` 的终止度量为 $N-c$，其中 $N$ 是赋值槽数，$c$ 是已消费的事件数。一次处理可以追加多个事件，因此剩余事件数本身不一定递减。每个继续步骤都保持 $N$，令 $c$ 增加 1，又有 $c\leqslant |L|\leqslant N$。最终轨迹保留原前缀和旧赋值，无冲突时队列已耗尽。初始非空时至少消费一项。

该定理保留每个可达非空状态满足 `Ready` 的前提。它没有假设整个队列会成功或提前假设队列进展。尚须从生产装桶、学习、回跳、增量和重启构造中推出 `Ready`，并证明监视关系的完备性。没有冲突且队列耗尽本身不足以推出所有子句的传播闭包。

## 第一唯一蕴含点和入库

`Clause` 用有符号整数列表描述子句。`Link` 记录支点、原因行及其库编号。`resolveRow` 删除冲突行的支点与原因行的反支点，合并剩余文字并去重。`canResolve` 要求两个支点确实存在且非零。`current` 按当前决策层的逆轨迹顺序选择尚在子句里的文字。

`phase` 在主阶段要求至少两个同层文字，且只能消去最新文字。约简阶段禁止消去同层文字。`derive` 遇到无效步骤即拒绝。`checkLearn` 要求两个阶段之间只剩一个指定的同层文字，结束时实际学习行无重复、首文字正确、同层位置仍唯一，且 `sameMembers` 在两个方向检查文字集合相等。根层文字也必须有原因，不能直接丢弃。

`resolution_sound`、`derive_sound` 对任意不给互补文字同时赋真的解释证明归结保持满足性。`first_stop` 和 `derive_order` 检查任意可接受步骤之前的切面及支点顺序。`learned_sound` 证明接受后的结果满足、首文字与唯一同层条件成立。`located` 和 `located_sound` 以一基编号转换后的真实库下标检查每一条依据，只接受与重放监视交换后的当前顺序完全一致的依据。`accept` 组合来源与归结检查。`insert_exact` 证明一次接受的学习行追加前后模型相同。`Session` 和 `learning_chain` 将该等价性推广至任意长的接受序列。

`replayCert` 维护当前子句库和 `Cert`。`BASE` 指定初始化后行数，`ROW` 逐行填充，`TOP` 是最高层赋值取反后的逆序列表。`START`、`RESOLVE`、`ASSERT`、`REDUCE` 和 `LEARN` 给出完整推导。`PUBLISHED` 必须等于实际入库行及其编号，才可供下一个冲突使用。回放拒绝不完整或越界的记录。`verifyCounts` 在 `UIP`、`GROW`、`INDEX`、`INSERT` 和 `BUMP` 之间检查数量与学习行中对应位置的变量号。`verifyFiles` 同时执行归结、既有浮点检查和跨文件核对。

证书的基库来自 `prepare` 的正式数据结构，`TOP` 来自诊断副本的轨迹。归结是独立重建的过程。对所有输入证明生产程序必然导出这样的证书、原始 CNF 与该基库对应、轨迹和每个原因编号均真实可达，仍属未完成工作。

## 位宽、分支与浮点

`natural_width` 直接验证生产代码计算的最小位数为 $\max(32,b+s)$，$b$ 是有效位数，$s$ 表示是否需给正十进制保留符号位。位数受物理加法上界约束。`arm_priority` 证明新最大标签可直接使用比较值，其余用原优先级。`Maximum`、`larger` 和 `maximum_step` 证明只保存运行最大值即可判定新标签是否严格超过所有旧标签。这是无符号标签的数值规则，未直接证明完整 Rattle 前端。

`threshold_bits` 由内核核对缩放阈值的位模式。`units_strict` 在指数相同与跨指数两种情形下证明解码严格递增，`unique_bits` 推出单射。`threshold_order` 将参考模型中与 $10^{90}$ 的比较化为位模式的整数比较。数学函数对自然数有定义，解释成 binary64 仅限非负有限数，不能把 NaN、负数或硬件指令正确性计入该定理。

## 运行

在 server_6 的 `results/solver-verification/repair/session/verified` 下设置上轮使用的隔离工具链。沿用 Charon 的前置入口并加入 `crate::elab::natural_width`。检查提取副本仅在 `sat.rs` 追加 `entry.txt` 的转调。先编译 `Logicsat.lean` 及六个前置证明，再执行

```sh
lean -j3 -DwarningAsError=true --root=../tests/lean -o test_cdcl_chain.olean ../tests/lean/test_cdcl_chain.lean
```

两份 `#eval` 分别读取 `../ordered/rust` 与 `../ordered/rattle` 的 `.cert`、`.scores`。成功时 `chain.log` 包含 29 条定理公理清单、六条回放摘要和退出状态。`rejected` 下二十二份拒绝日志与正式检查分开。
