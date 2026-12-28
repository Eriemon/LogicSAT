# rattle/src/general/script.rt

`tokenize` 在双引号内保留空格，在非引号区域切分字段并处理注释。`source` 按顺序收集 `read_verilog`、`read` 的文件、定义和头文件目录，处理 `prep`、`hierarchy`、`synth` 的顶层和有限选项。`-formal` 定义 FORMAL。`resolve` 仅枚举显式包含目录下的 vh 和 svh 文件，保留先找到的同名条目。`pair` 分别保存两侧的顶层、文件顺序、综合标记和保留层次名称，转为同一个 `Plan`。

## Yosys 查询序列

`yosys` 把每次 SAT 查询解析为独立的 `Plan`。按命令顺序保留本次设计的源文件、模式和顶层。在一条查询末尾可选择一个模块。未指定顶层时只允许单模块库。`design -reset` 清空后续查询的设计环境，已经记录的查询保留其输入。允许在文件之后追加一段带终止标记的内嵌 Verilog，单独读取其中的分号与换行，未闭合时报错。没有把脚本文本传给 shell 的路径。

同库 `miter -equiv` 通过 [Miter::build](../general/hierarchy.md) 构造顶层，可配合 `expose -shared`、`-make_assert`、`-make_outputs` 和 `cd`。另一条路径允许分别读取和重命名两侧后证明 `trigger` 为零。`-ignore_gold_x` 转换为有方向的 X 比较，限于重命名的双侧比较。其他输入组合会被拒绝。

`proc`、`flatten`、`opt`、`memory_map`、`chformal -lower` 等准备步骤由内建展开、布尔图化简、存储器和性质建模承担。`synth` 在对应侧生成与门和反相边的布尔网络。`setattr -set keep_hierarchy 1 */t:MODULE` 核对名称并保留具名连接。以上操作没有生成 Yosys 综合网表。

`async2sync` 支持单时钟性质采样及带确定常量复位的统一事件组。`formalff -clk2ff` 令每个采样步执行一次更新。`-ff2anyinit` 将未初始化的寄存器改为初始形式量。`select -assert-count N TOP/t:$anyinit` 要求紧随一条 SAT 查询，在构建设计时按实际转换的寄存器字计数。`read_verilog -icells` 支持已列出的内部逻辑单元和触发器。

## EQY

`eqy` 以作业文件所在目录为相对路径的起点。`[gold]` 与 `[gate]` 分开解析，`[script]` 同时作用于两侧。对 `[options]`、`[match]`、`[collect]`、`[partition]`、`[strategy]` 核对字段数量及顶层作用域，再交给 [rules](../general/rules.md)。`[recode]` 以寄存器名保存编码对，拒绝重复来源，在状态遍历时核对宽度及覆盖。多个策略的有效深度取原生可执行项中的最大值。X 传播开关当前为整个作业共享，按最后一个显式值决定，默认开启。

`job` 处理 `-j`、`-d`、`-m`、`-t` 和 `-k`。并行度限定为 1 至 64。默认遍历全部组合分区，临时模式与保留目录互斥。只准备且未指定目录时采用去掉扩展名的作业路径。实际创建目录和错误码由 [main](../general.md) 处理。

## 增补的命令

`Transform` 按顺序存储 `copy`、当前模块的 `splice` 和库内重命名。`cd` 切换所选模块。`expose -shared -evert-dff` 先记录模块对，再通过 `miter -equiv` 按名称登记。后续查询可在同一源库中选择多个已登记的 miter。仅接受证明 `trigger` 为零及对应的成功或失败检查。实际检查由 [equiv](../general/equiv.md) 完成。

`eqy` 同时核查两侧配置是否存在。`stat` 打开实际设计统计。`memory -nomap` 保留数组形式直至内建展开。`async2sync` 支持单时钟性质、内部锁存器及可分离的异步控制与动态加载。多边沿断言交给 `clk2fflogic`。输入中出现外部 `exec` 时拒绝作业，绝不执行。`-` 从标准输入读作业，普通运行可不保存目录，准备或续跑要有显式目录。

`template` 以仅创建新文件的方式写出双侧输入、顶层和深度 10 的原生 SAT 策略。拒绝会改变命令结构的字段。`job` 对 `-b`、`-f`、`-c` 和临时模式检查互斥性，`-P` 只可随续跑使用。目录交由 [rules](../general/rules.md) 验证。

## 形式化与映射步骤

`yosys` 可在一个模块库中建立多个 miter 并依次执行 SAT。`Transform::Share` 和 `Count` 分别表示互斥算术资源共享和变换后的计数校验。`fminit` 及定宽等价计数交给 [formal](../general/formal.md)。没有求解命令的初始化或并行多路器脚本只创建准备任务。`read_rtlil` 接受文件或内嵌文本。后继为 `assertpmux` 时保留专门的断言路径，其余命令使用 [已映射网表](../general/rtlil.md) 的解析路径。

单独的 `equiv_opt -assert simplemap` 比较粗细两套同步触发器模型。多时钟脚本按原顺序记录 `design -save`、`-stash`、`-import`、`simplemap` 和单元计数，再由 `clk2fflogic` 连接各自的全局采样模型。未完成转换的快照会报错。


`yosys` 解析 `sim` 的有限激励与回放命令，在脚本切换设计之前保存对应源文件和顶层。`logger -expect error` 只接受受支持的预期差异，仿真时核实是否实际发生。`source` 为每一边独立记下 `-icells`。`eqy` 识别用于命名和分网的 `rename -hide`、`splitnets`、`setattr` 等指令。保留逻辑及完整输出证明义务，通过位索引访问线网。`delete -output` 才改变观察端口。`+/xilinx/cells_sim.v` 对应已建模的数字单元。`sim -w` 记录切换顶层前的封装，要求双方都有明确的 `setundef -zero -undriven -init`。没有写回步骤时，两边相同的零填充规则直接选择零初态。不会执行配置中的外部程序或任意 Yosys 变换。


`yosys` 支持用 `select -set` 保存显式整线列表，在 SAT 参数中引用 `@名称`。设计重置时清空相应选择。`job` 解析 `-g / --debug` 和有限的 `-p` 分区查看命令。`eqy` 只将已知的功能库预处理声明解释为 [SkyWater](../general/skywater.md) 数据读取，不执行配置文本。需要输入原语及库源码并在 gate 中实际读取该声明指定的路径。其它外部命令继续拒绝。


## RTLIL 文件与时钟策略

EQY 一侧的 `read_rtlil` 接收一个文件，按配置所在目录解析，标为内部单元输入。两个设计的 `clk2fflogic`、`memory_map -formal` 选择分别进入作业。普通 SAT 脚本可接受文件和内联 RTLIL。在下一条命令能确定是否走 `assertpmux` 后才选择翻译方式。`proc` 和 `memory_map` 的受支持效果由读取阶段的过程与存储器建模提供。

没有快照操作的 `clk2fflogic` 也需要记录显式转换。否则会丢失对前后时钟电平的条件判断。`async2sync` 的采样与离散边沿转换有各自的先决条件。任意外部命令继续在解析时拒绝。


## 对象选择与时钟顺序

`index_objects` 在第一次选择时建立 [对象索引](../general/rtlil/selection.md)。来自 `read_rtlil` 的设计保留原始对象和连接，普通 HDL 使用当前模块的线网声明。命名集合可以保留单元、存储器和进程。用于 SAT 参数时只投影当前模块的线网，保持信号拼接顺序。设计重置清除原有索引。仅进行对象检查的脚本可独立完成，不会产生 SAT 证明状态。

`prepare_il` 在知道实际命令顺序后翻译内联 RTLIL，并为 EQY 文件选择相应的读取路径。`source` 在首次出现 `memory_map -formal` 时记录此前是否已经要求边沿转换。`pair` 和 `yosys` 将两侧顺序写入计划。普通映射、先采样再映射和先映射再采样对混合写口的影响见 [存储器文档](../general/rtlil/memory.md)。


## 延迟重建

`yosys` 记录层次、过程、展开、正式映射、清理和综合操作。进入对象检查或读取已保存的 SAT 线网集合前，以当前输入库调用 `Graph::rebuild` 并清空待处理阶段。没有选择请求就不会为检查目的重复展开。脚本维护独立的随机序列状态，`design -reset` 清空设计和选择，但不会使连续的随机操作退回第一次抽样。


## EQY 前端的准备阶段

`rattle/src/general/script.rt` 的 `source` 分别跟踪两侧的 `memory_map`、`memory_map -formal`、`memory`、`memory -nomap` 和 `synth`。显式映射、显式保留、未指定的含义不同。`eqy` 把处理状态传给策略校验。仅允许形如 `exec -- sleep N` 的非负整秒字面量转换成原生等待，检查解析和累计是否溢出。命令替换、其他程序、额外参数均不能进入外部进程。已有工艺库数据导入继续按固定的读取契约处理。

准备阶段仅识别合法的字面等待时长，由 Rattle 标准库定时。任务中的文本不会作为 shell 命令执行。

## SAT 查询的单次 RTLIL 转换

普通脚本查询先克隆当前 Side，在这一份局部副本上调用 `prepare_il`。它按 memory_map 与 clk2fflogic 的相对次序生成内联文本和输入前缀。`parse_with_source` 需要检查内联源码是否存在，且可从命令末尾解析出额外的模块选择，所以必须在最终确定顶层之前调用。

`resolve_prepared` 仅对已就绪的输入检查来源、查找头文件并在需要时推断唯一顶层。解析选项前把内联文本的所有权交给 Plan，解析后交还局部 Side 完成顶层解析，再移动到最终 Plan。整个查询复用同一份转换结果，不会重复调用 rtlil::mapped，也不会让当前查询消耗后续查询的原始输入。其他入口继续通过 `resolve` 先准备再解析。
