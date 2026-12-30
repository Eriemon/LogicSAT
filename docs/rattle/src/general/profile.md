# rattle/src/general/profile.rt

在服务器设置 `LOGICSAT_PROFILE=1` 后，命令在标准错误输出一行以 `> INFO: [profile] ns` 开头的分阶段纳秒记录。默认关闭，标准输出的模型、公式与证书保持不变。报告中的端到端速度另用关闭计时的程序测得。

`start` 在首次调用读取开关，启用时记录单调时钟与所在线程的父阶段累计量。`Span::drop` 在离开作用域时扣除嵌套阶段，并把本次完整耗时计入父阶段的子时间。`report` 在进程结束时按固定顺序读取各阶段累计值。各线程独立计时，跨线程相加反映累计工作量。不能把有工作线程的总和当作墙钟时间。

| 字段 | 对应工作 |
| --- | --- |
| dispatch | 参数、分派、输出和没有单独计时的过程 |
| parse、link、model | 文件读入与语法树、层次连接、初始设计结构 |
| frame | 组合状态、寄存器后继和离散事件响应，包括这些路径上的布尔运算 |
| arithmetic | 位权抵消、除法递推识别和分段证明 |
| cofactor、diagram | 小输入全覆盖、控制条件分解、交错位序决策图 |
| cnf | 提取公式与稀疏变量重编号 |
| search、propagate、analyze、order | 其余 SAT 搜索、传播、冲突分析与回跳、分支次序 |
| proof、model_replay | 内部证明重放或显式证书检查、布尔模型回放 |
| blif_write、blif_check | 导出映射网表、检查输入网表，扣除已单列的工作 |

对比 FPGA 时只将可迁移的一个完整阶段算作节省上限。递归调用、图对象和共享表之间的数据传输成本需单独量化。计时操作本身有成本，短阶段主要用于定位。


`group` 与 `Group::drop` 报告包含子任务的分组墙钟时间、求解次数和冲突次数。`start` 在进入搜索和处理冲突时更新可选计数。`simplification` 包含候选筛选与局部 SAT，`cuts` 包含独立目标，`control_round` 按控制关系迭代，`projection` 包含后继搜索，`temporal` 覆盖剩余时间展开。组时间已包含求解和复核，不能与 `[profile] ns` 直接相加。计时关闭时不进行原子计数。


`incremental` 只在开启计时时统计开始求解的独立数据库数、假设查询次数、当次搜索产生的学习行数及跨查询保留的决策层累计数。`report` 用单独的 `[incremental]` 行输出。`kept_levels` 不是命中查询次数。控制阶段的墙钟需合并所有 `control_round` 及 `control_goals`，再对不同轮次求中位数。


## 增量统计

`reused_model` 在启用 `LOGICSAT_PROFILE` 时把模型完整匹配的次数写入原子计数器。末尾 `[incremental]` 的 `reused_models` 表示省去的 SAT 查询次数，`queries` 只统计实际送入会话的请求。相加不能推导证明数量。`control_round` 和 `control_goals` 的分组墙钟时间相加得到控制阶段时间，`temporal` 记录时间展开与归纳。并行线程内累加的传播、证明和搜索时间可能彼此重叠，不可直接相加成端到端耗时。


## 公式构建与归纳细分

`projection` 仅在创建压缩后的固定公式时累计一次，并记录原始子句数。`report` 的 `[prepared]` 输出投影数和行数，`[incremental]` 的上下文数按实际启动查询的私有求解器统计。一个投影可以服务多个上下文。`kept_levels` 是保留的决策层数总和，不能直接换算成省下的传播次数。

`base_goals` 检查实际初态，`unroll` 构造下一帧，`initial_candidates` 核对加强候选的初始条件，`strengthen` 证明候选，`final_build` 和 `final_solve` 分别覆盖归纳末步建库与求解。它们都已经包含在 `temporal` 中。`check_goals` 也包含在 `control_goals` 中。报告合计时不重复相加。


## 逻辑锥缓存计数

`cuts` 仅在性能分析开启时报告 `sweep_cache`。`hits` 是已核对完整局部公式的命中次数，`stored` 是本轮保存的不同公式数。计数不等于消除的节点数。`reused_models` 同时计入加强查询和末步查询中完整满足新假设的已检查模型。阶段报告以 `simplification`、`control_round`、`control_goals` 和 `temporal` 的墙钟时间比较，内部细分时间不重复加总。


## 投影细分

`successor_batch` 输出每轮编号、原图变量上界、实际使用的变量数、子句数、回放节点数及后继数量。`project_build` 记录集合编码和回放锥构造。`project_search` 包括变量编号、基础搜索和最终证明检查，`project_prepare` 和 `project_check` 是它的子项。`project_replay` 包括编号恢复、检查前提及加入控制集合。上层 `projection` 还包含样本收集和临时对象释放。子阶段不可重复相加。

## 开关复用

main 在分派命令和启动工作线程前调用 init，按字节读取一次 LOGICSAT_PROFILE。1 与 stages 均开启计时。主入口与带时限快速尝试仅在值为 1 时强制选择原有通用诊断路径。

LOGICSAT_PROFILE=stages 启用与日常命令一致的分派。startup 记录 main 内的参数收集，read 为 RTL 和 DIMACS 主文件读取。原有分阶段记录仍为线程内排除嵌套的累计时间。另行输出 [process] main_ns，起点为 main 确定开启诊断后，终点为准备生成报告之前，不含进程创建、加载器、诊断报告输出或回收。主线程墙钟不能与跨线程累计时间相加。旧值 1 仍保留原通用诊断模式。

## 分离诊断路径

MODE 是仅用于诊断的原子整数，初值 OFF 使用非零哨兵 u64::MAX，使只读启动路径的标志位于已初始化数据段。关闭时不写，只有启用统计时才存入 GENERAL 或 STAGES。enabled 和 force_general 只读取模式，不再反复访问环境或检查初始化锁。没有其他状态经该变量发布。报告生成独立于入口，不在普通模式下展开格式化代码。start 在禁用时返回空 Span，active_span 独立处理计数和线程局部时间。Drop 只在有起始记录时调用 finish，扣除嵌套时间。启用诊断后才开始 main_ns 的计时，包含参数收集和诊断模式下的回收，不包含最初开关读取、进程加载、最终报告或外部等待。
