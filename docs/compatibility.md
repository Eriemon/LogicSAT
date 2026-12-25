# LogicSAT 与 Yosys SAT、EQY 的源码对照

本表以 RTL 等价性验证为范围。参考版本为 [Yosys f67048a5f](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/sat.cc) 与 [EQY d35005d](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/src/eqy.py)。查阅的文件与这两个提交的 Git 对象逐个核对。Rust 产品不链接、加载或启动参考工具。

## 如何解读覆盖率

- **SAT** 在 [参数解析段](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/sat.cc#L1123-L1359) 找到 51 个选项和 2 个别名。37 个针对性对照用例覆盖 53 种拼写，选定的观测项均一致。18 份原版脚本覆盖 27 次查询或证明、3 份仅生成约束或断言的准备任务和 2 份波形任务。额外的初始状态测试有一处归纳判定差异，详见下文。
- **EQY** 对两个工具分别输入 [examples/simple 的 10 个原始作业](https://github.com/YosysHQ/eqy/tree/d35005d5a794d800484782baf840f8ccee88a649/examples/simple)。10 个最终判定相同。另对 6 份处理器原始作业和 1 份 SkyWater 工艺库作业分别执行核验。合计 17 份示例中 15 份证明等价，2 份出现预期分区差异。原生综合、内部划分和求解策略与上游有差异。
- **测试依据** 公开回归入口见[命令行测试](tests/rust/test_equivalence.md)、[增量查询](tests/rust/test_incremental.md)和[RTL 示例](tests/complex_rtl/README.md)。本文后半部分保留各阶段的历史结果，原始日志和私有输入单独保存。当前发布的支持边界与测试数量见 [v1.0.0 发布说明](release/v1.0.0.md)。

## SAT 选项

编号从 0 起。除退出状态外，参考工具报告模型、无解、证明或反例时核对相应类别。枚举用例还比较模型数，未知位最大化检查显示的 X，文件输出检查三个文件都生成。并未穷举选项组合、逐位比对全部模型或要求输出文件字节相同。

| 参考位置和选项 | 原生行为与限制 | 对照编号 |
| --- | --- | --- |
| [1123–1156](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/sat.cc#L1123-L1156) `-select-solver` | [Plan::parse](rust/src/equiv.md) 仅选择 `logicsat`。参考使用 `minisat`。未知引擎拒绝 | 0 |
| `-verify`、`-verify-no-timeout`、`-falsify`、`-falsify-no-timeout`、`-timeout` | [main](rust/src/main.md) 区分证明、反例、普通查询无解和未决。使用原生截止时间，未模拟每次上游求解的开销。本组没有强制触发每个超时分支 | 1–7 |
| `-all`、`-max` | 逐帧按观测量去重。该版本 [枚举循环](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/sat.cc#L1690-L1740) 的 N 指首个模型之后的重试次数 | 8、9 |
| [1157–1172](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/sat.cc#L1157-L1172) `-maxsteps`、`-initsteps`、`-stepsize` | [temporal](rust/src/induction.md) 设深度和尝试间隔。默认最多 128 步，显式上限 4096 | 30–34 |
| `-ignore-div-by-zero`、`-ignore_div_by_zero` | [binary](rust/src/logic.md) 把除数非零加入帧条件。[参考除法路径](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/kernel/satgen.cc#L848-L919)。两态补码除余按向零截断实现，另核对符号、零除数和最小负数。任意位宽和未知位组合尚未穷举 | 21、22 |
| [1173–1191](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/sat.cc#L1173-L1191) `-enable_undef`、`-max_undef`、`-set-def-inputs`、`-set-def-formal` | 使用两条布尔条件表示确定 0 和确定 1，未知位按包含关系扩张。固定形式量与逐帧量分开处理 | 12、13、18、25、29 |
| [1192–1216](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/sat.cc#L1192-L1216) `-set`、`-set-def`、`-set-any-undef`、`-set-all-undef` | [selection 与 constraints](rust/src/equiv.md) 支持常量、同宽信号、位、片段、逗号拼接、整线名称、通配及命名集合运算以及 `~0` 和负十进制。输入 RTLIL 的对象和连接选择见[对象选择](rust/src/selection.md) | 1–7、10、11、14、15、19 |
| `-set-assumes`、`-prove-asserts` | 合并带执行条件的立即假设和断言。参考侧使用 `chformal -lower`。时序断言语言仍有限制 | 23、24 |
| [1217–1240](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/sat.cc#L1217-L1240) `-tempinduct`、`-tempinduct-def`、`-tempinduct-baseonly`、`-tempinduct-inductonly`、`-tempinduct-skip` | 区分完整归纳、基本情形、独立步骤与附加假设。前缀和跳过的基本情形语义不同。见 [归纳循环](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/sat.cc#L1441-L1635) | 30–34 |
| [1241–1265](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/sat.cc#L1241-L1265) `-prove`、`-prove-x`、`-prove-skip`、`-seq` | 有限时域查每个被选采样点。归纳时 `-seq N` 先推进 N 帧。`-prove-x` 放宽性质左侧未知位。矛盾环境单列错误 | 10、11、15–17、26–34 |
| [1266–1295](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/sat.cc#L1266-L1295) `-set-at`、`-unset-at`、`-set-def-at`、`-set-any-undef-at`、`-set-all-undef-at` | 按位处理通用值、当前帧覆盖和取消。同名定义性条件按帧覆盖。复杂重叠切片仍需逐项比对 | 16–18、25 |
| [1296–1314](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/sat.cc#L1296-L1314) `-set-init`、`-set-init-undef`、`-set-init-def`、`-set-init-zero` | 初值、未知、自由二态、全零分别处理，可按寄存器切片覆盖初值。自由初值的参考实验同时开启 `-enable_undef`。双侧自由初始对应需要明确关系 | 26–29 |
| [1315–1343](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/sat.cc#L1315-L1343) `-show`、`-show-inputs`、`-show-outputs`、`-show-ports`、`-show-regs`、`-show-public`、`-show-all` | 观察端口、寄存器或显式信号。后两项都枚举原生帧的可见信号，名称空间与综合后的 RTLIL 有差异 | 0、7–9、11–14、18、26 |
| [1344–1359](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/sat.cc#L1344-L1359) `-ignore-unknown-cells`、`-ignore_unknown_cells` | [hierarchy](rust/src/hierarchy.md) 只允许有显式声明的空黑盒，给输出分配自由值。缺少签名的 IP 保留错误 | 35、36 |
| `-dump_vcd`、`-dump_json`、`-dump_cnf` | [save_trace](rust/src/equiv.md) 输出首个模型，CNF 描述原生查询。命名、门结构、编号和显示格式允许不同 | 20 |

### 上游原始 SAT 脚本

逐份核对固定提交 [tests/sat](https://github.com/YosysHQ/yosys/tree/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/tests/sat) 的 18 份脚本及外部 RTL。双方直接执行未改写的 `.ys`。16 份按退出码、查询次序和结果类别对照，另 2 份核对 FST、VCD、窗口比较和预期错误。私有回执为 `results/incremental/yosys_scripts.json` 与 `results/incremental/waves.json`。

| 原始脚本 | 查询数 | Rust 执行路径 |
| --- | ---: | --- |
| [asserts.ys](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/tests/sat/asserts.ys) | 1 | 复位前缀、组合性质和单时钟断言采样 |
| [asserts_seq.ys](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/tests/sat/asserts_seq.ys) | 10 | 选择 5 个模块，分别归纳和展开 2 帧，两组均有 2 项通过与 3 项预期反例 |
| [counters.ys](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/tests/sat/counters.ys)、[counters-repeat.ys](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/tests/sat/counters-repeat.ys) | 2 | 同库 miter 与共享内部输出，分别使用 for 和 repeat 的计数器 |
| [initval.ys](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/tests/sat/initval.ys) | 2 | 10 帧带初值的比较，重置设计后读取内嵌触发器并求模型 |
| [set_def_formal.ys](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/tests/sat/set_def_formal.ys) | 2 | 验证普通未知初态与要求确定的形式初态，前者有解、后者无解 |
| [sizebits.ys](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/tests/sat/sizebits.ys) | 1 | 无输出的性质模块，静态数组维度、端点与大小 |
| [async2sync_latch.ys](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/tests/sat/async2sync_latch.ys) | 1 | 电平锁存器复位优先及保持，检查 2 个采样点 |
| [expose_dff.ys](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/tests/sat/expose_dff.ys) | 2 | 比较共同触发器边界，覆盖反向时钟与复位、不同位段拆分 |
| [splice.ys](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/tests/sat/splice.ys) | 1 | 复制原模块，将组合切片和拼接显式连线后构造断言 miter |
| [bug2595.ys](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/tests/sat/bug2595.ys) | 准备 | [assertpmux](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/assertpmux.cc#L130-L180) 对未使用内部输出默认关闭使能，`-always` 时检查至多一条选择线有效。另以 S=11 复核违规 |
| [fminit_noexpand.ys](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/tests/sat/fminit_noexpand.ys) | 准备 | [fminit](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/fminit.cc#L115-L149) 保留窄右值的比较宽度。附加枚举得到 001、011、101、111 |
| [fminit_seq_width.ys](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/tests/sat/fminit_seq_width.ys) | 准备 | [按拍约束](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/fminit.cc#L150-L200) 另查 7 帧序列 000、001、011、011、010、010、010 |
| [dff.ys](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/tests/sat/dff.ys) | 1 | [simplemap](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/techmap/simplemap.cc) 对比 5 个同步触发器位的控制优先级和数据 |
| [clk2fflogic.ys](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/tests/sat/clk2fflogic.ys) | 1 | [历史值、边沿与异步控制](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/clk2fflogic.cc#L300-L350)，18 个状态位、10 帧有限证明 |
| [share.ys](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/tests/sat/share.ys) | 3 | [激活条件](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/opt/share.cc#L778-L902) 的互斥性、乘除共享计数和全部输出 miter |
| [grom.ys](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/tests/sat/grom.ys) | 0 | 写入 FST 和 VCD，再以普通比较和两种方向性 X 匹配回放。完整交叉读回覆盖 161 个采样点、322 次输出比较 |
| [sim_counter.ys](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/tests/sat/sim_counter.ys) | 0 | 按作用域回放激励，验证候选侧 X 的放宽方向。反向检查在 10 ns 捕获预期差异 |

[同步性质处理](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/async2sync.cc#L71-L127) 和 [共享内部信号](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/expose.cc#L375-L444) 在本实现中分别映射为下一帧可见的检查和额外的可观察端点。`expose -shared -evert-dff` 支持寄存器布局一致且各侧事件统一的模块。仍不支持一般异步电路变换和任意选择表达式。受支持的转换边界见 [script](rust/src/script.md)。

### 内部单元与输入格式

逐行核对 [satgen.cc](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/kernel/satgen.cc) 中直接出现的 78 个 `ID($...)` 标识。这一统计不包含由 `is_builtin_ff()` 间接识别的所有触发器家族。不能由标识数推导整个 SAT 引擎的覆盖率。

| 范围 | 对照方法 | 已知边界 |
| --- | --- | --- |
| [70 种组合单元](rust/src/word_cells.md) | 84 组参数，3,584 个两态输入组合，比较两端完整输入输出真值表 | 未穷举所有位宽、无效参数和四态输入 |
| 6 种形式单元及附加的 6 种触发器 | `$anyconst`、`$anyseq`、`$anyinit`、`$initstate`、`$assert`、`$assume` 和触发器在 25 组检查中对照判定和退出码 | 形式初态和逐拍自由值分开处理。任意事件交错不在这些检查中 |
| `$scopeinfo`、`$input_port` | 核对源码中不产生约束的元数据分支 | 不计为独立功能仿真用例 |
| [信号解析](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/kernel/rtlil.cc#L5685-L5810) 及 [网表读取](rust/src/rtlil.md) | 19 组信号及算术对照，另有 8 个模块分别从 RTL 和实际导出的 RTLIL 读取，共 16 次验证 | 支持名称表、初值、连接、[过程](rust/src/rtlil_process.md)、[存储端口](rust/src/rtlil_memory.md)及已实现单元。限制见下文 |

### 初始状态的额外检查

[形式单元建模](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/kernel/satgen.cc#L1225-L1410) 包括时序状态、`$anyinit`、`$anyconst`、`$anyseq`、`$initstate`、断言和假设。LogicSAT 对前三种自由值支持相应的声明属性。`$initstate` 描述初始事件，普通后继事件为假。

单比特寄存器 q 初值为 0，每个上升沿执行 `q <= $initstate`。检查 q 恒为 0。首帧 q 为 0，第一次更新将 q 写为 1，因此第二帧已经违反性质。

| 参数 | 固定版 Yosys | LogicSAT |
| --- | --- | --- |
| `-seq 2 -prove q 0 -verify` | 第 2 帧前缀内失败 | 第 2 帧反例 |
| `-tempinduct -maxsteps 3 -prove q 0 -verify` | 归纳步骤报告成功 | 第 2 帧反例 |

在这个输入上保留能由有限展开重放的反例。原生归纳为任意起点保留初始相位，首次转移后清零。状态关系遍历也区分寄存器取值相同的初始状态和后续状态。两项追加检查单独记录于 `phase.log`，不计入上述 37 项。

## EQY 作业

| 上游源码 | LogicSAT 落点 | 支持范围及差异 |
| --- | --- | --- |
| [参数与目录](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/src/eqy.py#L46-L115) | [job](rust/src/script.md)、[execute](rust/src/main.md) | 支持 `-j`、`-d`、`-t`、`-k`、`-m`、`-g`、原生 `-p stat` 与 `-p "select -list"`、帮助、版本、标准输入、`--init-config-file`、`-b`、`-c`、`-P` 和保留备份的 `-f`。已有工作目录须有本工具标记。`-k` 延用本地全部分区遍历。`-p` 只查看原生分区，不转交任意命令。八种外部执行路径不启用 |
| [配置](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/src/eqy.py#L150-L251) 与 [设计准备](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/src/eqy.py#L291-L420) | [source、resolve、pair、eqy](rust/src/script.md) | `[gold]`、`[gate]`、`[script]`、`[options]`，支持 `splitnets` 和 `insbuf`。只接受列出的准备指令。`synth` 使用原生与门及反相边，不执行 Yosys 综合流水线 |
| [搜索与对应](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/src/eqy.py#L458-L634) | [patterns、mapped、bind](rust/src/rules.md) | `nodefault`、`gold-match`、`gate-match`、两方向 `final-`、`gold-nomatch`、`gate-nomatch`。通配、字符类、正则捕获与目标替换。顶层作用域及扁平名字，受 Rust regex 语法限制 |
| [规则展开](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/src/eqy.py#L634-L737) 与 [内部划分](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/src/eqy_partition.cc#L1365-L1668) | [partitions](rust/src/rules.md) | `solo`、`group`、`join`、`bind`、`solo-group`、`solo-join` 及相应否定规则。`name`、`merge`、`path`、`sticky`、`final`、`amend`、`ramend` 等映射到输出集合。精确的单元分片、增补逻辑和中间网表布局仍有区别 |
| [重编码](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/src/eqy_recode.cc#L121-L186) 与 [两侧组合](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/src/eqy_combine.cc) | [prove、state_projection](rust/src/induction.md) | 对访问到的控制状态验证显式编码及默认项。要求基础关系和后继闭合。一般化内部状态映射和多时钟调度仍受限 |
| [策略和 SAT](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/src/eqy.py#L764-L907) 与 [SBY、IMCTK](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/src/eqy.py#L908-L1018) | [eligible、native、schedule](rust/src/rules.md) | 按序处理 `pin`、`apply`、`noapply`，`dummy` 跳过。`sat` 运行原生求解。部分 `sby`、`imctk` 目标使用相同的原生引擎。接受 SBY 的 `option mode prove`、`option depth`、`option timeout`。没有运行外部 SMTBMC、ABC PDR 或 IMCTK。内存已按原生前端展开。原生时序任务按作业取深度和 X 设置，不完全模拟逐分区策略 |
| [任务与状态](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/src/eqy.py#L1064-L1265) | [schedule](rust/src/rules.md)、[main](rust/src/main.md) | 组合任务并行导出每份 CNF、证明、状态和策略日志。时序任务执行整体关系证明。未重建上游的 Makefile、日志树、统计格式及全部退出行为 |

### 补充检查和未闭合项

[上游目录处理](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/src/eqy.py#L253-L287) 在强制模式会删除旧目录。原生实现选择保留编号备份。续跑组合任务时重建每个分区的公式，只在公式一致且 DRUP 对当前公式验证成功时使用已有证明。清理模式使匹配的缓存失效。时序准备只导出状态目标，正常运行重新证明。

逐一执行 [上游 tests/python](https://github.com/YosysHQ/eqy/tree/d35005d5a794d800484782baf840f8ccee88a649/tests/python) 中 31 份配置。使用独立的结果目录，不执行 Makefile 的清理命令。复跑后 30 份退出码一致。原来的 4 处差异分别记录在 逐项结果 与 控制作业 中。

| 配置 | EQY | Rust | 核对结果 |
| --- | --- | --- | --- |
| `equivalence_problem` | 1 | 1 | 显式映射只用于 gold，gate 侧 regfile 仍需 X 传播无法接受的动态存储器。补齐对应映射后两端完成证明，故障版被检出。 |
| `problem_occured` | 1 | 1 | 保留动态存储器的分区没有可用 SAT 策略。补齐 gate 侧映射后原生证明覆盖 1,102 个下一状态位和 102 个输出位。 |
| `sat_timeout` | 2 | 0 | 原策略在 1 秒和 60 秒预算下均超时。Rust 在 1 秒内结束。Yosys 独立的 `equiv_simple` 证明了 2,059 个比较点，修改 trap 后剩 1 个未证明点。 |
| `timeout` | 124 | 124 | 两端受到相同的外层 2 秒限制，124 为限时工具退出码。不加外层限制时，两端均在 10 秒准备等待后通过。 |

| 处理器原作业 | Rust 与 EQY | 实际检查内容 |
| --- | --- | --- |
| [nerv_change_pass](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/examples/nerv/nerv_change_pass.eqy) | PASS | 覆盖 40 组状态和 6 个输出的方向性细化归纳 |
| [nerv_change_fail](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/examples/nerv/nerv_change_fail.eqy) | FAIL | 两侧都指向 `nerv.next_rd`。额外以六拍指令序列验证第六拍有效写数据分别为 1 和 0 |
| [nerv_synth](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/examples/nerv/nerv_synth.eqy) | PASS | 对应 39 组状态，未匹配的 `trapped_q` 在参考侧自由取值。1,169 个非平凡位级目标均完成证明。合并重复写数据后，这些目标通过 174 个不同的切分查询核对 |
| [picorv32_modified](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/examples/picorv32/picorv32_modified.eqy) | PASS | 184 组状态和 18 个输出。允许参考初始未知，验证候选常量后继对应的定义位约束 |
| [picorv32_vivado](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/examples/picorv32/picorv32_vivado.eqy) | PASS | 按原作业先在封装下执行 100 拍，再验证指定的 6 个输出和 2,616 条状态位关系。控制状态投影、分批后继搜索及三步归纳完成剩余证明 |
| [risc16f84](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/examples/risc16f84/risc16f84.eqy) | FAIL | 两侧均指向 `pic_16f84_core.eep_dat_reg`。独立仿真在相同分区输入下验证计数器从 100 到 101 时写数据由 0 变成 0xAA。自由内部状态从硬件复位的可达性未证明 |

[SkyWater SPM](https://github.com/YosysHQ/eqy/tree/d35005d5a794d800484782baf840f8ccee88a649/examples/spm) 在两侧均通过。Rust 直接读取原语和单元定义，展开 28 个功能模型，在对应的任意状态上证明 64 个后继位和一个输出。反相输出会检出差异，破坏触发器表会拒绝建模。参见 [功能库处理](rust/src/skywater.md)。

上述脚本结果限定于指定版本和输入。支持的 [仿真](rust/src/sim.md) 只覆盖数字端口和单采样时钟。[综合网表检查](rust/src/netlist.md) 使用独立的状态对应、控制投影和归纳证明，保留作业要求的输出。多时钟分区反例不保证芯片上电后一定可达。任意选择表达式、第三方工艺库、外部命令和逐个引擎命令语义未完全覆盖。

## RTL 前端和复核

- [脚本 miter](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/miter.cc#L41-L71) 支持同库比较、共享输入、两侧输出和断言，也保留受限的双侧重命名及 `-prove trigger 0` 流程。完整设计数据库操作、任意优化命令和通用脚本扩展不在当前解释器内。
- [RTL 解析](rust/src/rtl.md)、[展开](rust/src/elab.md)、[数字原语](rust/src/cells.md) 均在产品内部实现。厂商单元只覆盖已列的数字配置，不提供精确器件时序。MIG 接口检查只用于封装。
- [证明复核](rust/src/proof.md) 支持文本 DRUP、DRAT、LRAT，并可从 DRUP 导出 LRAT。原始 CNF 的证书只覆盖该公式。组合分区证明还依赖分区生成和已证明的前提。状态投影、算术恒等式和整条前端链路尚无统一外部证书。


## 过程、存储与时钟的补充核对

核对了固定提交中的 `proc_rmdead.cc`、`proc_mux.cc`、`proc_memwr.cc`、`memory_map.cc`、`kernel/mem.cc` 和 `clk2fflogic.cc`。原生实现读入数字过程、嵌套选择、非连续位赋值、同步更新、读写端口、复位和存储初值。形式存储映射支持按位写入。普通时间步中的时钟信号可以作为数据自由变化。显式边沿转换保留历史、使能、异步加载与同时更新语义。参见 [时钟转换](rust/src/clocking.md) 与 对照报告。

NERV、NERV 变体和 PicoRV32 的直接 RTL、原始过程、映射后网表与合并存储器网表共 720 个逐拍端口值一致。另有 5 个跨表示归纳作业和 3 个故障作业。输出和状态的检查口径、原始配置与参考策略失败原因分别保存在 汇总 和 逐位统计。

## 锁存、触发、存储与 SAT 选择

新增的 对照报告 和 源码索引 记录每个参考文件和实际版本。

| 上游模块 | Rust 对应位置 | 已核对的行为 |
| --- | --- | --- |
| `frontends/rtlil/rtlil_frontend.cc`、`kernel/satgen.h` | [RTLIL](rust/src/rtlil.md) | 定宽有符号位串、过宽截断、特殊状态在 SAT 中的值与未知标记 |
| `kernel/rtlil.cc`、`passes/cmds/select.cc` | [命名选择](rust/src/script.md) | 当前顶层中的线名、方向、位宽过滤和命名集合栈运算 |
| `proc_dlatch.cc`、`proc_dff.cc` | [过程](rust/src/rtlil_process.md)、[状态](rust/src/storage.md) | 保持反馈、透明锁存、非连续更新目标、异步优先和动态数据加载 |
| `clk2fflogic.cc`、`async2sync.cc` | [采样](rust/src/clocking.md) | 多触发检查、相反极性、多时钟分别写同一总线的不重叠位段、置清冲突和复位释放 |
| `kernel/mem.cc`、`memory_share.cc`、`memory_map.cc` | [存储端口](rust/src/rtlil_memory.md) | 分离端口按 ID 排序、打包宽口、逐位写使能、形式映射的异步写 |
| `eqy.py` 读写两侧 RTLIL、分区和策略 | [原生作业](rust/src/script.md)、[证明](rust/src/refinement.md) | 七组跨表示归纳和七个故障设计，参考 Yosys 另做六步检查 |

逆向写优先矩阵违反固定版本的端口顺序约束。普通存储单元存在多个互不相关的数据边沿时，参考的 `proc_dff` 同样拒绝。两类输入均保留明确错误。53 个 SAT 选项在样本中出现并不代表所有组合都已覆盖。

## 对象选择、组合反馈及同一存储器上的混合端口

| 参考实现 | Rust 处理 | 本轮对照 |
| --- | --- | --- |
| `passes/cmds/select.cc`、`kernel/rtlil.cc` | [对象图](rust/src/selection.md) 保存单元、进程、存储器、属性、参数和线网，支持层次关系、别名、组合过滤及输入输出锥 | 49 项对象集合及 14 项私有名称集合一致，另用命名输入进行 SAT 证明 |
| `proc_dlatch.cc`、`clk2fflogic.cc` | [反馈](rust/src/feedback.md) 区分过程保持和组合方程，独立检查固定点存在性、唯一性与未知标记 | 22 组波形共 496 个输出读数一致，另核对了含 X 的互锁数据和无解、多解负例 |
| `proc_memwr.cc`、`memory_map.cc`、`kernel/mem.cc` | [源过程](rust/src/storage.md) 和 [RTLIL 端口](rust/src/rtlil_memory.md) 保留事件次序、异步直通及同址写优先 | 38 组波形共 1,056 个读数一致，覆盖不同进程顺序、两个时钟和异步写口 |
| `eqy.py`、`eqy_partition.cc` | 原生读取两侧及脚本顺序，按对应状态归纳并复核反例 | 本轮 15 个归纳作业及 7 个故障作业均符合预期，原版 Yosys 额外检查六步 |

前一轮报告 区分有限步检查和归纳。组合环无法在资源限制内证明唯一解时返回错误，不能由此断言设计不等价。


## 随机选择、阶段重建和动态写

本轮固定参考版本不变。详细结果 与 逐项索引 记录运行口径和输入。

| 参考实现 | Rust 支持 | 实测范围 |
| --- | --- | --- |
| `passes/cmds/select.cc` | [随机抽样](rust/src/selection.md) 按脚本维护随机状态，在单元与线网间无放回抽样 | 59 组，包含跨模块和再次抽取 |
| `hierarchy.cc`、`flatten.cc`、`opt_clean.cc`、`simplemap.cc`、`synth.cc` | [对象重建](rust/src/rebuild.md) 重建可达模块、扁平实例边界、过程驱动、存储器、门与连线，重新绑定旧集合 | 74 组对象或数量 和 19 组带 SAT 的脚本 |
| `frontends/ast/simplify.cc`、`proc_memwr.cc`、`memory_collect.cc`、`clk2fflogic.cc` | [动态写](rust/src/storage.md) 处理动态行、位、定宽正反向片选、循环掩码、多个时钟及异步写 | 400 个读数，另有 5 组归纳和 5 组故障 |

针对支持的数字语义做对象重建。前端生成的名字、单元数和技术映射结果可能与任意外部 ABC 变换不同。未实现所有厂商对象、任意外部引擎调度、运行时才能决定终止条件的写循环及物理时序模型。`-auto-top` 不会猜测多个独立根之间的设计意图。CVDP 仅有候选源文件，不能按独立双侧设计统计。


## CVDP 结构检查和求解优化

本轮全量报告 和 106 条原编号复核 使用 指定 Linux 服务器 上相同提交的 Yosys 和 EQY。源码文件、参考版本以及脚本索引见 本轮覆盖表。上面的历史记录仍指向各轮原始结果。

| 参考位置 | 原生实现与界限 |
|---|---|
| `passes/hierarchy/hierarchy.cc` 与 `passes/cmds/check.cc` | [顶层选择](rust/src/blif.md)、[名称展开](rust/src/hierarchy.md) 和 [写者检查](rust/src/drivers.md) 分别处理多根的层级深度、带下标的生成作用域、静态冲突和未驱动行。Yosys 有时在 `opt_clean` 之后不再报告原始驱动重叠。 |
| `frontends/ast/simplify.cc`、`proc_mux.cc`、`proc_dlatch.cc` 和 `proc_dff.cc` | [读取](rust/src/rtl.md)、[表达式和帧](rust/src/elab.md)、[锁存历史](rust/src/storage.md) 覆盖两维打包索引、输入任务、当前帧函数读、常量表达式转换、整型端口和保持。B07 的过程内校验位在锁存器关闭期间与参考综合结果不同，保留与原始 RTL 仿真相符的值。 |
| `kernel/satgen.cc` 和 `passes/sat/sat.cc` | [短子句](rust/src/sat.md) 保留归一化和独立证明复核。[反馈](rust/src/feedback.md) 可在同一输入与旧状态下验证两个不同稳定解。 |
| `src/eqy.py` 中的分区及 `sat -tempinduct` | [原生关系归纳](rust/src/netlist.md) 以剩余目标支持集选择加强候选，并行检查首个归纳步骤。[截断锥](rust/src/sweep.md) 按完整编码缓存。保持 100 个预热边沿和全部原判断目标。 |

原先 Yosys 接受、Rust 未完成的 56 条中，50 条完成映射复核，2 条出现初值与连续驱动冲突，4 条具有多个稳定解。原先相反方向的 50 条中，46 条被拒绝，4 条仅按各自限定条件完成对照。另有 3 条源级写入冲突由全量复跑发现。这一阶段有 4 份配置的退出行为不同。新一轮已降到 1 份，原因是实际求解用时不同。参考端配置调度、用户自定义外部命令、任意技术映射和所有语言构造均不属于已证实完全相同的行为。


## 存储器策略、保持语义和候选原件

上一轮汇总 以原始 173 条未完成记录为固定集合，原 ID 与内容地址见 逐条结果。新增 19 条映射复核，9 条 Yosys 接受但有冲突或多解的候选在三个入口均被拒绝。B07 保留源 RTL 的保持语义。使能时，参考端有定义的校验位与分离组合过程的结果相同，关闭时存在可重放的确定值差异。

| 对照源码 | 对应实现 |
|---|---|
| [EQY 存储器策略](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/src/eqy.py#L858-L948) 和 [分区属性](https://github.com/YosysHQ/eqy/blob/d35005d5a794d800484782baf840f8ccee88a649/src/eqy_partition.cc#L1938-L1945) | [前端映射状态](rust/src/script.md)、[策略筛选](rust/src/rules.md)、[计时与未决](rust/src/main.md) |
| [过程锁存器提取](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/proc/proc_dlatch.cc#L578-L649) 和 [X 传播](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/cmds/xprop.cc#L959-L971) | [保持值](rust/src/storage.md)、[语法](rust/src/rtl.md)、[帧求值](rust/src/elab.md) 和 [驱动检查](rust/src/drivers.md) |
| [SAT 归纳与预算](https://github.com/YosysHQ/yosys/blob/f67048a5fb06a16f3cbfe5aa84924cdd9cc68f0d/passes/sat/sat.cc#L1450-L1608) | [原生归纳](rust/src/netlist.md)、[逻辑锥简化](rust/src/sweep.md) 与 [并行只读编码](rust/src/logic.md) |

原生策略检查按设计统一筛选，参考实现按分区检查。原生实现保留同一任务中允许的 Rust 证明路径，不能启动任意外部引擎或脚本。B07 的保持期综合差异和前述初始相位差异仍单独记录。


### 上一轮的执行数

本次程序 的 135 项 Rust 测试在 Debug 和 Release 下均通过。1,145 条候选中 991 条完成映射复核。Yosys 和 Rust 同时完成 977 条，顶层名称均一致。反向差异中 14 条完成了单独对照，9 条有写者冲突或多解，另有 145 条两端均未完成。详见 逐条结论 与 全量统计。原始参考的限时行为、B07 的综合差异及 154 条未完成项均保留。


## 引入独立网表检查前的差异复核

构建 `9ff3dddc31de` 对 1,842 条清单执行了完整回归。697 条有预期的任务符合预期。两种编译模式各通过 142 项。前述提交的 SAT 脚本、EQY 作业以及 173 条历史候选也已重新核对。本轮结果 和 逐件边界 记录每个数字的范围。

- [参数类型](rust/src/rtl.md)和[表达式求值](rust/src/elab.md)保持有符号数组整字的符号，片选后按无符号求值。混合运算在求值前确定公共上下文，正确区分无类型参数和显式单比特参数。按实际声明方向计算跨界片选。旧版对两份去掉符号的故障变体给出等价，新版均找到反例。
- [存储器](rust/src/storage.md)和[事件控制](rust/src/clocking.md)按时钟域解析复位，展开常量循环并验证覆盖。二维未打包数组按声明方向归一化再转线性地址。对单维越界的非可移植用法，Rust 与此处固定版 Yosys 对照，详见方向测试。
- 原件对照共 977 条。976 条在指定输出与时间范围内一致。D0178 仍为 B07 保持期差异。这里的算术分解是外部检查，Rust 命令行没有新增分解策略。事件首帧、零初态两帧和排除双向外部驱动的结果不能推广为任意状态下的等价证明。
- 额外 EQY 配置仍有 `sat_timeout` 的退出码差异。154 份原件未通过映射检查。另有上述初始相位、原生策略和外部引擎支持范围等限制。


## 严格独立网表检查

上一轮构建 `4a7dd200fcd9` 引入 [独立状态转移](rust/src/transition.md) 和 [字运算分解与分组 SAT](rust/src/decompose.md)。`equiv-json` 支持扁平 JSON 网表和原始 RTL。它不调用外部求解器。必须同时处理所有观测位、事件和配对的更新，证明条件中保留两侧未定义位。原始 `equiv-blif` 仍是二态映射自检，不能替代独立参考。

977 份独立比较得到 115 份组合证明、748 份对应初态归纳和 14 份零初态归纳。先前只比较首帧或两帧的 848 项中有 754 份完成归纳。对 877 份成功结果分别反相一个参考输出位，全部产生明确的单步差异。中间版曾忽略 RTL 的 X 和 Z，见撤回原因。这项故障注入不等于穷尽所有设计故障。

当时的限制包括 47 份未确定的观测或更新、10 份单步差异、29 份表示或映射拒绝、14 份未决或超时。详细条件见逐项记录。此前 154 份原件仍未经映射复核，它们与这 977 份不重叠。上游时间预算、四态赋值、异步事件和外部策略仍存在覆盖边界。


## 独立网表的全量复测

归纳基线 `fcd8284529d8` 的研究范围仍是 RTL 等价性检查。独立比较中，115 份组合设计、770 份从任意对应初态、39 份从共同零初态、3 份从指定有效复位完成证明，共 927/977。每个编号按批量运行的首个成功条件归类，补充试验单列。原来的 100 项中新增 50 项，其余 50 项中有 33 份 RTL 观测或更新含 X/Z、5 份参考含 X、1 份只有已定义部分一致、11 份有单步差异。

Rust 程序对两个三态总线用例比较了外部输入、驱动和输出使能，并将原件越界读与映射过程中的地址截断分开检查。[树形存储与栈的归纳](rust/src/transition.md)和[直方图归纳](rust/src/histogram.md)都需对实际转移验证前提。D0185 和 D0189 虽然转移等价，但两侧都不产生完成信号。D1032 两侧均会丢失输入中的非零元素。不可据此声明符合算法规格。

全量清单仍含单独的 154 份未映射原件。两种 Rust 构建各通过 158 项测试。17 个上游示例的最终判定一致，另 31 项配置有 `sat_timeout` 这一处退出码差异。上游有限数据集不能证明每一种 RTLIL、事件、时限及外部引擎配置都等效。

## 复位反例和四态轨迹

四态重放基线 `4c53fd9dcbb2`复用了相同的 977 份独立参考。全状态结论和初态条件均未改变，单独增加 50 份定位和 11 份事件重放。其中 8 份从复位看到输出分叉，1 份无复位锁存器在先写后保持时分叉。D0934 的内部写回不同，复位后输出却可证一直为零。D1033 的原始过程在 Icarus 中未收敛，不能把两种综合模型的输出差异写成原始 RTL 的完整重放结论。

单设计四态查询可以[提前代入确定输入](rust/src/equiv.md)，并在有限轨迹中保留复位未写到的初始 X。7 个树搜索器的 42 组四态查询均逐拍匹配原件。二态映射不能表示原件取未知值时的全部行为。不能用二态波形匹配覆盖四态失败。

全量记录与覆盖表分开登记原件映射、独立参考、带期望的任务和上游专项。两种构建各 164 项测试通过。上游额外配置的 `sat_timeout` 时间预算差异、154 份映射未完成原件以及严格的 50 份未证明原件仍保留。

## 计费地址、组合反馈与控制分区

历史构建 `55bfa1feecba` 的 977 份独立网表结果为 115 份组合、769 份任意对应初态、40 份零初态、3 份显式复位、50 份非成功。D0138 的单次任意前态查询变成未决，另有覆盖四种指令并比较选择器本身的分组证明。带期望的 697 项、506 项组合子集、全部 1,145 份 CVDP 映射尝试、两种构建各 167 项 Rust 测试以及上游对照均已重跑。仍保留 `sat_timeout` 的配置差异。

D0261 原件同时具备输入边界问题和此前的算术开销。已实现有定义条件的被除数等式证明。普通和折叠地址保护对照均已闭合。D1033 组合过程的非阻塞更新可反复触发，补丁移除自读并在接受新请求时清空直方图。仅清桶时不发出成功结论。详见 50 项归因与能力边界。


## 独立选择器、额外遍历和前瞻式累加

构建 `a3c407896b0f` 在 977 份独立参考中完成 115 份组合、770 份任意对应初态、39 份零初态、3 份显式复位证明。927 份逐项反相后均检出差异。D0138 原始参考在同一个 `equiv-json` 进程中闭合，三种保留状态宽度的变换也分别闭合。减少至 1,184 个寄存器位的参考不具有原来的逐位状态对应，未记通过。

D0188 只修改根插入，保留额外的右子节点检查。D1035 只在请求到达时清零计数，保留下一桶累加。两个诊断副本都通过零初态归纳，基准原件分别报告未定义读与单步差异。详见单项对照和原件复核。

1,842 条清单均执行，697 份带期望的作业及 506 项组合子集符合期望。1,145 个 CVDP 原件中 991 份映射，154 份仍未映射。Yosys SAT 的 18 个脚本和 53 个选项探针及 EQY 的 31 项配置对照单独记录。`sat_timeout` 退出差异仍在。单个功能探针通过不代表已覆盖该选项的全部语法组合。

## 任意对应初态与并发故障

构建 `5d59654c9b00` 原件比较共 977 份。115 份组合、773 份任意对应初态、36 份零初态和 3 份显式复位证明，50 份保持非成功。D0177、D0640、D0644 均使用原始独立网表，一次直接完成任意对应初态证明。D0640 在 3 位控制状态的全部编码上检查定义性，没有添加只允许正常业务状态的前提。通过局部 SAT 与 RUP 检查的合并量和剩余端点分开报告。

Debug 并发诊断覆盖了同核 1、4、8、16 和 32 路，每份模型都能重现第 16 位的真实差异。1,842 条 benchmark 全部执行。154 份映射未完成、50 份独立比较非成功和一项 `sat_timeout` 配置退出差异分别登记，详见对照范围。

## 两个便携版本的对照

跨平台验收 比较 Linux x86-64 静态版与同机 Wine 下的 Windows x64 版。1,842 条清单和 977 份独立参考逐项判定相同，50 份原件仍非成功。两端都检出 927 份独立输出反相和 50 份状态更新差异。对 `down.sv` 的下降方向动态写入，两个 Rust 版和 Icarus 的 20 帧一致，Yosys 在三帧输出不同。`sat_timeout` 中上游 EQY 的策略超时，两个 Rust 版都能完成，改坏单侧 trap 后均在第二帧报告反例。Windows 时钟数据仅适用此次 Wine 环境。

## 并行分配优化后的回归

本轮结果同时覆盖 Linux 静态 glibc、Linux 静态 musl 和 Windows 经 Wine 运行的版本，各 174 项测试通过。977 份独立参考逐项结论与历史一致。保留 50 份非成功，重放 927 个输出反相和 50 个状态故障。全部映射复测三者均为 991/1,145，第一次 Windows 映射的额外一次未检出、D0138 额外变体的首次未决及复测另列。`sat_timeout` 和动态选择 `down.sv` 的已知上游差异仍保留。
