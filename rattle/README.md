# LogicSAT · Rattle 实验版

独立的 Linux x86_64 命令行程序。从 [v1.3.0 源码](https://github.com/Eriemon/LogicSAT/tree/v1.3.0) 构建后，运行 `./rattle/logicsat --version` 核对 `LogicSAT 1.3.0 Rattle`。预编译文件见[最近的二进制发布](https://github.com/Eriemon/LogicSAT/releases/latest)。使用带运行时索引检查的 `#![dialect(Rust)]` 方言。保留为常见二态设计和 DIMACS 编写的快速路径，并将本项目 Rust 基线的通用算法一次性移植到 [general.rt](src/general.rt) 和 [general/](src/general/)。构建和运行不读取 Rust 产品的源文件，不链接或调用 Rust 产品，也不依赖另一版本预先生成的图或证书。

## 构建

从仓库根目录执行，先将环境变量 `T` 设为已引导的 Rattle 源码目录。该目录应包含 `build/rattle`、`library/` 和 `examples/zlib/`。实测工具链与验证结果见[报告](../docs/rattle/validation.md)。以下直接构建供测试和计时使用，未执行 AnTT 证明。另有独立的 [Bazel 目标](../docs/rattle/BUILD.md)。

```sh
"$T/build/rattle" build --unproved -O3 --whole-program --threads 8 \
  --crate-name logicsat --output rattle/logicsat \
  --library-crates core,os,access,heap,global,alloc,std \
  "core=$T/library/core/src/lib.rt" "os=$T/library/os/src/lib.rt,core" \
  "access=$T/library/access/src/lib.rt,core,os" "heap=$T/library/heap/src/lib.rt,core,access,os" \
  "global=$T/library/global/src/lib.rt,core" "alloc=$T/library/alloc/src/lib.rt,core,global" \
  "std=$T/library/std/src/lib.rt,core,access,alloc,global,heap,os" \
  "format=$T/examples/zlib/format/src/lib.rt,core,std" \
  "lemmas=$T/examples/zlib/lemmas/src/lib.rt,core,std,format" \
  "bytes=$T/examples/zlib/bytes/src/lib.rt,core,std,format,lemmas" \
  "common=$T/examples/zlib/common/src/lib.rt,core,std,bytes,format,lemmas" \
  "inflate=$T/examples/zlib/inflate/src/lib.rt,core,std,bytes,common,format,lemmas" \
  logicsat=rattle/src/main.rt,core,std,inflate
```

## 使用

```sh
v=./rattle/logicsat
g=tests/complex_rtl/test_gold.sv
c=tests/complex_rtl/test_gate.sv
"$v" equiv shift32 "$g" -- "$c" -verify
"$v" induct fifo4 "$g" -- "$c" -reset rst 1 -verify
"$v" equiv fifo4 "$g" -- "$c" -DINJECT_FAULT=1 -reset rst 1 -seq 10 -verify
```

第三条命令返回 1，首次差异在第 6 帧。输出包括各帧输入、两侧全部输出和差异信号。指定复位时先施加一个有效上升沿，随后复位持续无效。每帧在更新前采样。有限深度内无差异只返回 `BOUNDED N`。归纳关系不闭合返回 `UNKNOWN`。使用 `-verify` 时反例或未决返回 1。无效输入、未支持语法或资源限制返回 2。脚本必须同时读取状态和退出码。

`sat FILE.cnf` 输出满足模型或以空子句结束的 RUP 证明。仅对 UNSAT 输出使用 `drup FILE.cnf < proof`。通用证明入口还处理带删除的 DRUP、DRAT、LRAT 和 derive。

## 范围

命令与选项见 [CLI 手册](../rust/README.md)。`--version` 单独标识 Rattle。支持 read、sat、equiv、induct、prove、cnf、check、证明复核、BLIF 导出与比较、equiv-json、Yosys 风格脚本和 EQY 配置。简单查询在快速路径得到完整判定时返回。遇到无法解析或证明的结构时，由同一个 Rattle 进程从原始输入建立通用查询。脚本、时限、未定义值处理、通用状态关系、VCD、WaveJSON 和 FST 由通用模块实现。

两版均以项目支持的 RTL 与脚本子集为准。具体一致性见[验收记录](../docs/rattle/validation.md)。Rattle 的 [EQY 正则表达式](../docs/rattle/src/general/pattern.md)不含完整 Unicode 属性和全部内联标志，[FST](../docs/rattle/src/general/wave.md)限数字信号。不能将通过现有回归外推为任意第三方输入完全一致或生成的文件逐字节相同。Rust 仍是发布版。

## 复测

[无标签设计逐项复核](../docs/rattle/sources.md)覆盖上一轮未完成的 154 份原件。[163 项性能优化](../docs/rattle/targeted.md)与[三版计时驱动](../docs/tests/rattle/test_performance.md)记录组合设计、公开样例和 SAT 的测量方法。

在 Linux 选择可用逻辑 CPU。以下命令需要已构建的两个版本、Python 3、Icarus Verilog 和 vvp。在脚本名后传入待比较的 Rust 可执行文件。没有本地私有数据时只执行公开部分。

```sh
taskset -c 7 python3 -B tests/rattle/test_equivalence.py rust/target/release/logicsat
taskset -c 7 python3 -B tests/rattle/test_sat.py rust/target/release/logicsat
```

有完整私有清单时，可复用项目的清单驱动。下列命令在仓库根目录运行。清单驱动和黑盒套件是独立的测试程序，使用 Rust 工具链编译。它们不参与 Rattle 产品构建。

```sh
cargo build --release --locked --manifest-path tests/benchmark/Cargo.toml --bin logicsat-benchmark
export LOGICSAT_BIN="$PWD/rattle/logicsat"
bench=tests/benchmark/target/release/logicsat-benchmark
"$bench" --comb --jobs 8
"$bench" --jobs 8
"$bench" --sources --jobs 8
```

`--sources` 的未解决项需与 Rust 对照，不属于带预期标签的任务。要独立编译黑盒套件，在同一 Rust 工具链下用上一步产生的 serde_json rlib 和依赖搜索目录。当前 Cargo 布局使用 `release/build/*/*/out` 时，Bash 可执行以下命令。

```bash
build=tests/benchmark/target/release
deps=()
for dir in "$build"/build/*/*/out "$build"/deps; do
    if test -d "$dir"; then deps+=("-Ldependency=$dir"); fi
done
serde=$(find "$build" -name 'libserde_json-*.rlib' -print -quit)
mkdir -p results/rattle
CARGO_BIN_EXE_logicsat="$PWD/rattle/logicsat" rustc --edition 2021 --test tests/rust/test_equivalence.rs \
  --extern "serde_json=$serde" "${deps[@]}" -o results/rattle/blackbox
results/rattle/blackbox --test-threads 6
```
