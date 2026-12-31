# Rust 生产函数与 Lean 精化

[证明文件](../../../tests/lean/test_translation.lean) 直接导入 [test_cdcl_source](test_cdcl_source.md) 及其前置模块。下文的函数名指自动生成的 `Logicsat.lean` 中的定义。无界数学列表用于写规格，执行使用 Aeneas 的定宽整数、可失败运算和借用回写函数。后置条件要求在给定不变量下成功结束。异常和越界没有被解释为成功。

## 扫描与冲突切面

- `Prefix` 限定游标范围并记录已排除的前缀。`First` 补充终点或首个未被排除的下标，`Progress` 分离循环的继续和返回。`advance` 证明一次前进一步，`scan_first` 以剩余长度为度量证明循环终止。
- `rejected` 与 `falsified` 分别解释反文字键和有符号文字。`rup_replacement`、`sat_replacement` 从第三个槽开始，既证明命中的下标，也是最早可替换位置。前提包括行长、每个赋值下标合法及有符号取负不会溢出。对一无所获的扫描，返回行长。
- `marked` 把轨迹位置映射到标记。`pivot_latest` 在给定前缀内存在标记的前提下，证明 `pivot_position` 返回最新标记，游标左侧仍有见证，已略过的右侧均未标记。该前提仍需从完整冲突循环不变量推出。
- `visit_exact` 证明 `visit_cut` 的标记、学习行、当前层计数及返回标志。`visit_event` 将单次活动度更新解释为对任意状态执行一次回调。`Event` 记录本次文字、下标、支点和决策层。`eventMask`、`markedAfter` 与 `event_marker` 将数学触发条件与生产标记操作对应。
- `CutStep` 表示访问和清除支点两种事件，`stepIndex` 取访问地址。`balance` 用自然数计算当前层计数，要求仅在正数时递减。`visits_balanced` 证明没有清除操作时此前提对任意输入自动成立。`referenceEvents` 产生应更新的有序下标，`applyEvents` 按原顺序折叠，`runEvents` 调用生成的 `visit_cut`，在清除事件执行切片写和定宽减法。`activity_order` 对任意满足边界与计数不变量的轨迹证明两种结果相同，保留重复下标和先后次序。它未证明生产循环产生了该轨迹，也未将 Rust 的浮点执行和重标度精化到 IEEE 754 模型。

## 双监视存储

`copy_exact` 检查分割点之前的原数据、写入的新前缀、剩余后缀及总长。使用 Aeneas 自带的 `split_at_mut`、区间索引及 `copy_from_slice` 规则。源区在分割点左侧，目标区在右侧，允许空复制。

`grow` 计算容量翻倍与 2 的较大者。`CanPush` 要求有效长度不超过容量、已有跨度落在存储中，仅在满桶时要求翻倍和新总长度可表示。`Pushed` 规定整张跨度表及整个数据向量。`push_exact` 分开推导两条路径。尚有空位时只写尾槽，满桶时先扩展、填充，再应用 `copy_exact`。新前缀之后有至少一个填入的待追加项。预留的其他槽也受等式约束。

`relocate_exact` 组合实际 `span`、`take_watch` 和 `push`。已知两桶不同、源位置在有效区、目标桶可追加，源槽替换为原尾项，源长度减少一，目标跨度不受源跨度回写影响。再对缩短后的完整向量执行追加规格。泛型证明显式保留 `clone(item) = ok item` 前提，不能凭 `Copy` 名称把任意提供的克隆实现当作恒等。物理存储的变换已给出，所有调用点维持桶不相交及抽象监视关系的证明仍需连接。

## RTL 字节边界

- `blank` 和 `identifier` 给出转义名的终点。`Scanned`、`validScan`、`closing` 分别描述可达状态、扫描范围及停止条件。`byte_advance`、`scan_quoted` 验证循环，`escapeAt`、`closesAt` 独立定义转义状态和闭引号。`reachable_prefix` 与 `first_closing_quote` 共同排除跳过更早闭引号的可能。
- `lineSkip`、`blockSkip` 定义继续扫描的条件。`line_boundary`、`block_boundary` 处理两种注释的循环。`commentResult` 与 `comment_exact` 要求行注释消耗换行或到达末尾，块注释必须匹配正文中的第一个完整结束符。`tokenResult` 与 `protected_exact` 证明对空输入、普通首字节、转义名、完整及未闭合字符串的返回行为。
- `triple`、`pair` 枚举词法上的多字节操作符，`width` 用长度和前缀条件定义最长匹配。`operator_exact` 核对实际生成的分支及每次读取下标，目标是对任意非空字节串返回最长合法操作符长度，无匹配则单字节前进。该辅助函数在标识符、数值和受保护记号分派之后调用。完整分派、宏、实例和时序信号的语义对应仍待证明。

## 构建与复核

server_6 的 `results/solver-verification/repair/decision/refinement/translation/bounded` 保存生成模块、中间表示和编译记录。工具链沿用 [验证记录](../../solver-verification.md) 的隔离环境。Charon 在 x86_64 Linux 上按 `--preset=aeneas --sysroot miri` 逐函数指定 `--start-from`。四个整数内建函数继续显式包含，见 [前置证明](test_rup_force.md)。导入入口如下。

| 模块 | 提取入口 |
| --- | --- |
| `sat` | `holds`、`bucket`、`take_watch`、`copy_span`、`mark_cut`、`visit_cut`、`pivot_position`、`replacement`、`keep_level`、`audit_move` |
| `rup` | `key`、`force`、`replacement` |
| `rtl` | `quote_end`、`identifier_end`、`protected_len`、`comment_len`、`operator_len` |

当前 Charon 不接受固有方法作为直接提取根。在隔离副本 `sat.rs` 末尾追加 `bounded/entry.txt` 中的通用转调，唯一语句为 `a.relocate(i, pos, j)`。逐字节核对副本前缀及其他源文件。`push_exact` 和 `relocate_exact` 直接引用生成的原方法。入口本身无证明假设，未加入两个产品。

在 `bounded` 中运行 `aeneas -backend lean -dest . logicsat.llbc`。使用同一 Aeneas 后端设置 `LEAN_PATH`，按 `Logicsat`、`test_rup_force`、`test_watch_bucket`、`test_cdcl_source`、`test_translation` 顺序分别执行 `lean -j2 -DwarningAsError=true`，每个模块写出同名 `.olean`。测试模块源码位于 `../tests/lean`，用 `--root=../tests/lean`。检查 `strict.log`、`test_watch_bucket.log`、`test_cdcl_source.log`、`combined.log` 的退出状态和逐项 `#print axioms`。失败的完整入口仅记录在 `diagnosis.json`，不能把不完整生成物加入证明。
