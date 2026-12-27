# LogicSAT v1.0.0 · 验证与测量 / Validation and measurements

[中文首页](../../README.md) · [English](../../README-EN.md) · [Release notes](v1.0.0.md)

## README benchmark / 首页性能对比

[Chart / 图表](https://github.com/Eriemon/LogicSAT/blob/v1.0.0/assets/readme/benchmark.png) · [Gold / 参考](../../tests/complex_rtl/test_gold.sv) · [Gate / 候选](../../tests/complex_rtl/test_gate.sv) · [Faults / 故障说明](../tests/complex_rtl/test_gate.md)

The chart covers the four combinational tops in the public fixture. Each top has an equivalent pair and a second comparison with `INJECT_FAULT` enabled on the candidate. Each tool read the same two source files. All three proved the four correct pairs and found differences in all four faulty pairs. Measurements include process startup, parsing, checking and exit. EQY also starts subprocesses and writes intermediate files. These ratios describe the complete commands on these small designs. They do not measure solver throughput or predict performance on large sequential designs.

图表覆盖公开样例中的全部四个组合顶层。每个顶层各跑正确设计和单侧故障两次检查。所有工具使用同一组 RTL 文件。时间从启动进程前量到进程退出，包含读入、检查和工具自身的输出开销。EQY 还会启动子进程和写入中间文件。结果适用于本组小型组合电路的整条命令，无法据此推算 SAT 内核或大型时序设计的性能。

| Top / 顶层 | Check / 任务 | EQY (ms) | Yosys SAT (ms) | LogicSAT (ms) |
| --- | --- | ---: | ---: | ---: |
| `sat_mac` | Proof / 等价 | 1314.128 | 6160.395 | 12.116 |
| `shift32` | Proof / 等价 | 511.777 | 146.778 | 7.929 |
| `rr8` | Proof / 等价 | 262.485 | 44.451 | 5.083 |
| `secded13` | Proof / 等价 | 254.885 | 50.365 | 3.798 |
| `sat_mac` | Fault / 故障 | 1309.421 | 33.978 | 4.219 |
| `shift32` | Fault / 故障 | 271.510 | 134.919 | 4.842 |
| `rr8` | Fault / 故障 | 215.614 | 42.669 | 5.578 |
| `secded13` | Fault / 故障 | 231.246 | 35.370 | 3.822 |

- **Environment / 环境** · Ubuntu 22.04 x86-64, AMD Ryzen Threadripper PRO 7965WX. One logical CPU per tool and its children. LogicSAT 1.0.0 static musl (6,631,416 bytes), Yosys 0.71+243 `f67048a5f`, EQY 0.71-3 `d35005d`.
- **Sampling / 采样** · One warm-up, then seven timed invocations per tool and input. The tool order rotated through all six permutations. Each invocation used a fresh process and each EQY run used a fresh directory. 共 192 次运行，24 次预热不计入统计。只有正确结论及符合预期的返回码才计入数据，超时或解析失败不能计作发现故障。
- **Reading the chart / 读图** · The first two panels sum the four medians for proofs and for faults separately. The lower four panels show proof times. All horizontal axes start at 1 ms on the same logarithmic scale. 上方两个总时间分别对四项证明、四项故障检查的中位数求和。下方四幅图为各自的等价证明耗时。所有横轴从 1 ms 起，使用同一对数刻度。
- **Speedup / 加速比** · For each comparison tool, take its median time divided by LogicSAT's median for each task, then the geometric mean of those eight ratios before rounding. 使用未舍入时间计算，八项等权，得到相对 Yosys SAT 的 **19.0×** 和相对 EQY 的 **74.9×**。单个案例的倍率差异较大。

### Reproduction / 复现

Run from `tests/complex_rtl/` with all three executables available on the search path. Replace `rr8` with the top being measured. Add `-DINJECT_FAULT=1` to LogicSAT's comparison or immediately after `read_verilog -sv` on the gate side of the reference tools to select a negative case.

在 `tests/complex_rtl/` 下运行。下面以 `rr8` 为例。切换顶层时替换名称，测试故障时仅在候选侧开启宏。LogicSAT 和 Yosys 的负例均要求退出 1 且报告实际差异。EQY 的负例要求退出 2、FAIL 标记和 SAT 基础情形的反例。

```sh
logicsat equiv rr8 test_gold.sv -- test_gate.sv -verify
logicsat equiv rr8 test_gold.sv -- test_gate.sv -DINJECT_FAULT=1 -verify
```

Yosys · `yosys -Q -T -s check.ys`

```text
read_verilog -sv test_gold.sv
prep -top rr8
rename rr8 gold
design -stash original
read_verilog -sv test_gate.sv
prep -top rr8
rename rr8 gate
design -copy-from original gold
miter -equiv -flatten gold gate miter
prep -top miter
sat -prove trigger 0 -verify
```

EQY · `eqy -j 1 -d run check.eqy`

```ini
[gold]
read_verilog -sv test_gold.sv
prep -top rr8

[gate]
read_verilog -sv test_gate.sv
prep -top rr8

[collect rr8]
group *

[strategy simple]
use sat
depth 1
```

**Partitioning / 分区选择** · Omit the entire `[collect rr8]` section for the other three designs. On the correct arbiter, default EQY partitioning exposed grant bits as inputs to the index partition and failed to prove two partitions. Grouping the related signals retained every output. In a separate run grouping all four designs, EQY's `sat_mac` proof took 18,632.82 ms at the median, compared with 1,314.13 ms under default partitioning. The chart uses default partitioning wherever it proved the correct pair.

只有仲裁器使用上述合组设置。EQY 默认分区把部分 `grant` 位暴露为 `index` 分区的输入，正确设计的 `index` 和 `valid` 两个分区都未能通过。合组后保留全部输出，正确设计通过，故障设计仍产生反例。另一次对照将全部设计都合组，乘加器的 EQY 证明耗时明显增加。主图采用其默认分区计时。两套配置的计时分别绑定不同的逻辑 CPU，运行时段部分重合。

## FIFO example / FIFO 示例

The [reference](../../tests/complex_rtl/test_gold.sv) and [candidate](../../tests/complex_rtl/test_gate.sv) use the same input sequence. At full occupancy a simultaneous pop frees space for a push. The fault suppresses that write. After four writes and the simultaneous transaction, `full` and `level` first differ at observation 6. Data at the head still agrees.

第 0 帧执行复位。每个观察帧先比较当前状态，再推进时钟沿。表中的占用数来自实际模型。第 5 帧满时同时读写，第 6 帧才观察到输出不同。

| Frame | push | pop | Reference level | Candidate level | Reference full | Candidate full |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| 2 | 1 | 0 | 1 | 1 | 0 | 0 |
| 3 | 1 | 0 | 2 | 2 | 0 | 0 |
| 4 | 1 | 0 | 3 | 3 | 0 | 0 |
| 5 | 1 | 1 | 4 | 4 | 1 | 1 |
| 6 | 0 | 0 | 4 | 3 | 1 | 0 |

## Timing / 计时

One Linux x86-64 host, CPU affinity restricted to one logical processor per invocation, with a warm Wine session for the Windows binary. Each data point is the median wall time of seven new processes following one warm-up. The order of the builds and bounds alternated. All 96 runs produced identical counterexamples. The timer included startup, RTL loading, solving, replay and exit. These measurements apply to this FIFO example only.

同一台 Linux x86-64 服务器使用三个发布程序。每种构建分别测试 4 种深度，每种预热一次、正式测量 7 次，顺序交替。96 次都返回相同的第 6 帧反例。Windows 数字包含 Wine 的进程启动开销。表格单位为毫秒。

| Bound / 上限 | Linux musl | Linux glibc | Windows via Wine |
| ---: | ---: | ---: | ---: |
| 6 | 51.41 | 48.75 | 71.40 |
| 10 | 53.10 | 51.49 | 76.11 |
| 20 | 55.08 | 52.07 | 78.52 |
| 32 | 59.01 | 55.67 | 81.93 |

```sh
./logicsat-linux-x86_64-musl equiv fifo4 tests/complex_rtl/test_gold.sv -- tests/complex_rtl/test_gate.sv -DINJECT_FAULT=1 -reset rst 1 -seq 10 -verify
```

A counterexample deliberately returns 1 with `-verify`. See [other tests](../tests/complex_rtl/README.md) and the [shortest-prefix algorithm](../rust/src/counterexample.md).

## Test boundaries / 验收边界

- Each release binary passed 28 unit and 153 integration tests. All 697 tasks with expected outcomes matched, including expected counterexamples. The 506 combinational tasks are a subset of the 697.
- Each Linux build completed 991 of 1,145 candidate mapping checks. Windows completed 990 on the first run and 991 on a full rerun. The additional case passed four serial and sixteen concurrent retries. It had no actionable diagnostic on the first run. A successful mapping check covers the mapped circuit and injected fault under the stated conditions. It does not supply an independent RTL implementation.
- 每份程序各通过 181 项标准测试。1,145 项候选映射中仍有 154 项未完成。不能将其计入通过，也不能将该组结果解释为 1,145 对独立 RTL 的等价证明。私有样本不随版本公开。详见[数据集说明](../../dataset/README.md)和[已知差异](../compatibility.md)。
- Both Linux binaries are static ELF executables. The glibc linker warns that system name and user lookups may need compatible runtime components. The Windows x64 binary uses system DLLs and was checked under Wine. It has not been tested on a native Windows host.
