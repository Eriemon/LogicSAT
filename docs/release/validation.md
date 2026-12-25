# LogicSAT v1.0.0 · 验证与测量 / Validation and measurements

[中文首页](../../README.md) · [English](../../README-EN.md) · [Release notes](v1.0.0.md)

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
