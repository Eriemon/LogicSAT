# RTL examples · 组合与时序正反例

The [reference](../../../tests/complex_rtl/test_gold.sv) and [candidate](../../../tests/complex_rtl/test_gate.sv) each define eight tops. Define `INJECT_FAULT` to activate an error in the candidate. Each invocation selects one top.

在仓库根目录构建，或将下面的 `v` 设为下载的可执行文件。无需完整数据集。预期反例的 `-verify` 命令退出码为 1。若在脚本中执行，请单独核对这个退出码及状态行。

```sh
cargo build --locked --release --manifest-path rust/Cargo.toml
v=./rust/target/release/logicsat
gold=tests/complex_rtl/test_gold.sv
gate=tests/complex_rtl/test_gate.sv
"$v" equiv sat_mac "$gold" -- "$gate" -verify
"$v" equiv sat_mac "$gold" -- "$gate" -DINJECT_FAULT=1 -verify
"$v" induct fifo4 "$gold" -- "$gate" -reset rst 1 -verify
"$v" equiv fifo4 "$gold" -- "$gate" -DINJECT_FAULT=1 -reset rst 1 -seq 10 -dump_vcd fifo.vcd -dump_json fifo.json -verify
```

| 顶层 | 正确候选要求 | 故障候选的首个可见差异 |
| --- | --- | --- |
| `sat_mac`、`shift32`、`rr8`、`secded13` | 组合全输入等价 | 第 1 帧 |
| `crc16_stream` | 复位后归纳 | 第 2 帧 |
| `elastic_pipe` | 复位后归纳 | 第 4 帧 |
| `dual_ram` | 复位后归纳 | 第 2 帧 |
| `fifo4` | 复位后归纳 | 第 6 帧，`full` 与 `level` |

表中帧号采用默认输入空间。FIFO 在显式复位后连续四次写入，第五次同时读写。限制第一拍不能写入会把最短反例延后到第七帧。通过下列回归还可以验证先出错再恢复相等、下降沿和低有效复位等情况。

```sh
cargo test --locked --release --manifest-path rust/Cargo.toml --test rtl_contract datapaths
cargo test --locked --release --manifest-path rust/Cargo.toml --test rtl_contract shortest
```

[参考设计](test_gold.md) · [候选与故障](test_gate.md) · [最短反例算法](../../rust/src/counterexample.md)
