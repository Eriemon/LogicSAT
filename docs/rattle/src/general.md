# rattle/src/general.rt

通用路径从本项目 f730cf8 的同名算法一次性移植到 Rattle 方言。后续编译不需要 Rust 产品目录。下级模块中提及的历史样本和原实现的测试只用于解释设计依据，当前版本验收以 [Rattle 实测](../comparison.md) 为准。

命令行 `--version` 在读取用户输入前输出 `LogicSAT 1.1.0 Rattle`，发布时与两个 Cargo 包的版本同步。

入口注册 [counterexample](general/counterexample.md)。`equiv` 和带证明目标的 `sat` 仍由 `equiv::run` 统一处理，最短反例和导出波形不需要新的命令行参数。单文件运行不依赖外部 SAT 程序。

`run` 接收快速路径未处理的参数，按 EQY 与普通命令分别转换退出码。`execute` 对帮助、独立 DIMACS、证明复核、直接 RTL、Yosys 脚本和 EQY 配置分别分派。DIMACS 从文本创建变量域和子句。RTL 两侧分别解析模块库、连接层次和展开，再在同一逻辑图中构造指定的查询，避免把两侧无关的名称当成共享状态。

`verify` 从标准输入读取最多 64 MiB 文本，调用 [proof](general/proof.md) 复核，转换命令只在复核成立后输出。`check_proof` 对从两个 RTL 重新构造的差异公式执行同样的 RUP 检查。

`run` 使用标准输出传递查询结论、模型、公式或证书，诊断只写到标准错误。直接命令遇到无效输入返回 2，启用 `-verify` 时反例或未决返回 1。`eqy` 入口用 0 表示通过、2 表示验证未通过、1 表示配置或执行错误。任何异常退出、外层超时或截断都不能作为证明。

## 作业分派与结论

`execute` 从 `Plan` 复制两侧的综合选项、形式输入、除零约束和黑盒策略。只有普通 `read` 可以记录未驱动线并给出警告。指定 `-ip-boundary mig_axis` 时先核验接口，再展开封装，不开放双设计比较或性质证明入口。显式保留层次时先确认被选类型存在。

EQY 在两侧设计建立后才绑定名字。组合任务交给 [rules](general/rules.md)，有时钟的任务先检查每个输出都有可用原生策略，再交给 [induction](general/induction.md)。`-d` 使用新建目录，写入 `matched.ids` 和全局 `status`。组合任务可只导出分区，标为 `SETUP`。实际运行分开记录 `PASS`、`FAIL` 和 `UNKNOWN`。中断或缺少终态文件表示作业未完成。

`-verify` 需要正向结果，`-falsify` 要求确切的反例或普通模型查询的无解。未闭合归纳步、未决和搜索深度耗尽不能充当反例。对应的 `-no-timeout` 形式只在达到截止时间时放宽退出码。即使退出码为零，也要读取实际结果。

## 多次查询

`execute` 先取得有序查询列表，每次调用 `evaluate` 都新建逻辑图、模块库与证明状态。某条查询不满足退出条件时立即结束。上一条查询的限制、结果和学习子句不能进入下一条。允许只有性质而无输出端口的单设计 `sat -prove-asserts`，没有实际断言时仍报错。

`evaluate` 根据脚本设置构造内部触发器和 miter，在建立设计后启用单时钟采样。`formalff -clk2ff` 只允许单同步时钟。`-ff2anyinit` 按寄存器字为此前没有初值的状态分配一次形式初值，检查受支持的 `select -assert-count` 请求。未知初值的定义性由 `-set-def-formal` 决定。

## 网表与作业文件

`execute` 将 `blif`、`equiv-blif` 分派给 [BLIF 模块](general/blif.md)。只有比较器读取标准输入中的网表。`eqy --init-config-file` 调用配置模板生成器，不启动求解。

`evaluate` 按记录顺序处理模块复制、重命名和显式连接拆分，每次先核对源模块与目标名字，再构造 miter。`stat` 输出每侧端口、寄存器字和位数。时序证明要求每个输出至少有一个可执行的原生策略。如果所有满足条件的策略都给定有限超时，整体状态关系以其中最大值为截止预算。归纳步骤与有限重放的结论分别输出，日志标明实际后端。

## 计时和新入口

`main` 对整个命令设置 [阶段计时](general/profile.md) 的外层范围，结束时按环境开关向标准错误写计时结果。`evaluate` 在层次展开前应用 [时钟转换](general/clocking.md)、[触发器两侧映射](general/flipflop.md) 及 [共享](general/elab/sharing.md)。准备任务验证已有比较计数、约束宽度或实际生成的断言数。准备成功与 SAT 证明成功分开输出。


`evaluate` 先根据读取侧分别处理内部单元，按配置把结构原语降低到逻辑表达式。普通 `sim` 在构建顶层后直接进入仿真。EQY 可在两侧去除显式排除的输出端口，并在有 `sim -w` 的任务中执行封装初始化与归纳证明。多事件异步作业保留真实进程响应。`status` 只在有反例时给出 FAIL，证明未闭合保留 UNKNOWN。


`execute` 提供原生 EQY 帮助和版本查询。`evaluate` 根据每侧单独的 `-icells` 信息启用内部单元建模，设置 SAT 算术规则。由功能库作业触发时先解析实际单元、再展开和归并事件，最后验证状态排列。调试模式报告两侧标识及匹配数量。只选择 dummy 时返回未决，不能凭准备成功判为等价。


## 边沿转换调度

`evaluate` 先区分需要快照校验的转换和普通 `clk2fflogic`。快照及直接 `$dffsr` 的专门路径仍交给 `clocking::apply`，普通路径在层次处理后对选中的顶层调用 `sample_module`，以便表达式可见拆开的内部时钟。EQY 的两份输入各自传入 `sample_edges`、`formal_memory`，不会因另一侧使用了映射命令而改变本侧的事件定义。


## 存储器和时钟的转换次序

`evaluate` 在显式 `clk2fflogic` 或 `async2sync` 作业中按侧调用 [storage::lower](general/storage.md)。先识别锁存及带置清、异步数据的触发器，再走标准内部触发器和层次连接，最后对显式时钟采样。带快照的设计仍交给 `clocking::apply`。两侧可分别读取 RTL 或 RTLIL，转换选择互相独立。


## 变换顺序

`evaluate` 在层次展开前分别对两侧调用 `storage::mixed_writes`。计划中的 `formal_memory` 保留正式映射是否出现及其和边沿采样的顺序。普通存储和时钟处理仍按设计选择调用。进入 `clocking::sample_module` 时，只需判断是否允许形式多写端口，已经转换的全局步寄存器不会再次提取边沿。


## 候选批量检查入口

帮助文本列出 `blif` 与 `equiv-blif` 的 `-auto-top` 位置，显式顶层调用方式保持不变。两条命令都交给 [网表入口](general/blif.md) 直接解释。未明确启用时不根据文件名推测顶层。


## 原生验证入口

`rattle/src/general.rt` 的 `evaluate` 在设计构造后分别检查参考侧和实现侧的驱动。从命令行直接使用分步 SAT 时，若没有显式时钟转换且不处于内部单元模式，使用与 BLIF 相同的锁存历史表示。`execute` 在帮助信息中说明显式顶层、唯一根和按层级选根三种调用方式。仿真和验证仍是不同的执行入口。


## 等待、超时与直接归纳

`rattle/src/general.rt` 的 `evaluate` 使用 Rattle 标准库执行已验证的准备等待。它在策略计时之前发生，外层任务限时仍能终止流程。在没有显式时钟转换的直接归纳或 EQY 关系作业中，也对非内部单元两侧使用锁存历史表示。准备完成后检查保留存储器与策略是否相容，从实际可用策略计算深度与预算。日志记录归纳消耗和余量。结束前若 EQY 策略期限已过，则写 `TIMEOUT` 并返回未完成。外部两秒中断、内部一秒预算和反例是三种不同的情况。


## 参考网表入口

`rattle/src/general.rt` 的 `execute` 识别 `equiv-json TOP [-set-init-zero] FILE... -- REFERENCE.json`。复用 `blif::run` 的 RTL 读入，分别由 [transition](general/transition.md) 检查状态转移和 [decompose](general/decompose.md) 处理算术或剩余 SAT 目标。只有明确的组合或归纳成功返回 0。`STEP_DIFFERENCE` 是某个允许旧状态下的单步差异，`DEFINED_ONLY` 表示未知位阻止完整结论，`UNKNOWN` 表示查询未完成。这三种情况均返回 1，输入或求解复核错误返回 2。


如果端点或事件存在不能排除的 RTL 未知值，`equiv-json` 输出 `RTL_UNDEFINED` 并退出 1，不使用该位的布尔载荷判为相等。


## 独立网表的复位前缀

`equiv-json TOP [-set-init-zero | -reset PIN LEVEL] FILE... -- REFERENCE.json` 在顶层名之后解析一种可选初始条件。`-reset` 消耗一个端口名和一个 0 或 1 电平。没有该条件时保持任意对应前态。选项只传到独立 RTL 与参考网表的比较路径。无效电平、缺失参数或非标量输入不会回退到弱化后的证明。通过 `RESET_INDUCTIVE` 明示起点，检查失败按原来的反例、未决和输入错误分别退出。

## 入口的阶段计时和事件边界

`run` 内的 `load_sources`、`source_rewrites`、`tech_lower`、`link_designs`、`gold_design`、`gate_design` 和 `rule_setup` 分别围住源文件加载、预变换、技术单元展开、层次链接、两侧设计建立和规则绑定与作业准备。计时只在开启 `LOGICSAT_PROFILE` 时报告。命令启动、退出及析构没有强行计入某个阶段。

遇到已展开顶层的组合非阻塞自触发风险时，直接仿真和证明路径返回包含节点名的诊断。只读检查不要求求值收敛。独立网表的特殊入口可以报告综合关系差异，但在静态风险存在时禁止签发成功。

## 带时限的直接组合命令

`execute` 先按原规则生成 Plan。仅当参数指定普通文件路径、两侧各一个源、命令为 equiv、最后一个选项是正数超时且未开启分阶段计时时，才把不含末尾超时选项的命令交给[快速入口](main.md)，同时传入已经确立的绝对截止时间。两份文本各只读一次并沿用每份 400 万字节的上限。若推测执行失败，`evaluate` 把相同文本分别交给原前端的内联单元读取入口，避免文件二次打开或读到变化内容。带宏、头文件、特殊路径和多源输入保持原样。成功时直接沿用快速入口退出码。任何不支持或未完成的情况都继续使用刚才解析的 Plan，避免再次分配整段超时。脚本、归纳、多个源及其他验证模式维持原分派。
