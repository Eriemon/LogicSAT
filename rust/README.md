# LogicSAT 命令行手册

[English quick start](../README.md) · [中文快速入门](../README-CN.md) · [验证语义](../docs/roadmap.md) · [命令与语法覆盖](../docs/compatibility.md)

## 构建与运行

在仓库根目录使用近期 Rust 工具链。Cargo 首次构建需要下载锁文件中列出的依赖，已有完整缓存时可以加 `--offline`。

```sh
cargo build --manifest-path rust/Cargo.toml --release --locked
cargo test --manifest-path rust/Cargo.toml --release --locked
v=./rust/target/release/logicsat
"$v" --version
mkdir -p results
```

也可以使用 [GitHub Release](https://github.com/Eriemon/LogicSAT/releases/latest) 中的独立文件。将 `v` 换成目标文件路径即可运行下面的命令。运行时用户提供 RTL、网表或证明输入，产品不依赖外部 Yosys、EQY 进程或私有数据集。

## 随仓库提供的 FIFO 示例

```sh
"$v" induct fifo4 tests/complex_rtl/test_gold.sv -- tests/complex_rtl/test_gate.sv -reset rst 1 -verify
"$v" equiv fifo4 tests/complex_rtl/test_gold.sv -- tests/complex_rtl/test_gate.sv -DINJECT_FAULT=1 -reset rst 1 -seq 10 -dump_vcd fifo.vcd -dump_json fifo.json -verify
```

第一条命令完成复位后的归纳证明。第二条故意注入错误，预期退出 1，并输出 `c first_diff frame=6 signals=full,level`。见[样例与判定](../docs/tests/complex_rtl/README.md)。下文中的 `design.v`、`reference.json` 等是用户提供的文件。

## 独立网表检查

参考 JSON 来自另一条已扁平化并展开存储器的流程。产品本身只使用 Rust，仅读取给定文件。

```sh
"$v" equiv-json top design.sv -- reference.json
"$v" equiv-json top -set-init-zero design.sv -- reference.json
"$v" equiv-json top -reset rst_n 0 design.sv -- reference.json
```

第一条要求任意相同的对应旧状态都保持等价。第二条明确要求共同的零初态。第三条要求同一主时钟上先施加一次低有效复位，包括对复位转移的比较。只有实际确定的控制量才进入复位起点。成功时报告 `COMBINATIONAL`、`ALIGNED_INDUCTIVE`、`ZERO_INDUCTIVE` 或 `RESET_INDUCTIVE`。单步差异、未定义部分、未决和读入失败分别处理。见[证明边界](../docs/rust/src/transition.md)。

## 查询和反例

单反例模式下，`-seq N` 表示最多观察 N 帧，输出停在满足全部时间约束的最早差异帧。`c first_diff` 列出该帧所有失败输出或性质，`-show` 不改变判定。指定 `-reset` 后帧 0 表示复位转移，帧 1 显示复位后的状态。单时钟的 `clk 0->1` 表示本帧观察后的有效沿，`clk$sample` 单列时钟端口的模型值。`-dump_vcd` 和 `-dump_json` 会保存精简轨迹。多解枚举保留原始投影长度。见[搜索原理与重放说明](../docs/rust/src/counterexample.md)。

```sh
"$v" sat dut design.v -set enable 1 -show value -max 4
"$v" sat dut design.v -set-assumes -prove-asserts -seq 8 -set-init-zero
"$v" sat dut design.v -tempinduct -maxsteps 12 -set-init-zero -prove error 0 -verify
"$v" equiv dut gold.v -- gate.v -seq 2 -set rst 0 -set-at 1 rst 1 -set-init-zero
"$v" induct dut gold.v -- gate.v -reset rst_n 0
```

- 文件按列出顺序读取。`-I=名称=路径` 提供受控头文件，`-D名=值` 定义宏。另一侧顶层不同可用 `-top-gate`。信号常量支持十进制、`0b`、`0x` 和已支持的 Verilog 字面量。
- `-set-at` 在指定步覆盖 `-set`，`-unset-at` 取消该步的通用设置。`-set-def`、`-set-any-undef`、`-set-all-undef` 及其 `-at` 形式用于定义性约束。两个设计之间只约束共享输入。矛盾环境不能产生性质证明。
- 默认按二态布尔模型处理未定义常量。`-enable_undef` 显式建模未知位。`-set-def-inputs` 要求主输入确定，`-prove-x` 允许性质左侧的未知位，`-gold-x` 允许参考侧未定输出匹配候选侧的取值。比较时需保持两侧及参考工具的选项一致。
- `-set-init` 指定状态初值。其余未指定初值可显式选 `-set-init-zero`、`-set-init-def` 或 `-set-init-undef`。自由初态只用于单设计。`-reset PIN LEVEL` 先施加一次有效复位，要求该步确定状态，然后释放复位并开始记录。
- 有限展开时 `-seq N` 检查 N 个采样点。第一点观察初态，下一点观察第一次更新后的状态。`-prove-skip` 跳过指定数量的早期采样点。加上 `-tempinduct` 后，`-seq N` 变为归纳前缀，性质从第 N+1 帧开始检查。要从初态检查应省略前缀，使用 `-maxsteps` 指定最大归纳深度。
- `-show`、`-show-ports`、`-show-inputs`、`-show-outputs`、`-show-regs`、`-show-public` 和 `-show-all` 选择观测量。`-all` 枚举不同的观测结果，`-max N` 在首次模型之后再搜索至多 N 次。`-max_undef` 扩展已找到的未知位集合。`-dump_vcd`、`-dump_json` 写出第一份模型，`-dump_cnf` 导出查询公式。`-timeout` 是内部搜索预算，外层仍可独立限制执行时间和内存。

## 从 RTL 映射并独立验证 BLIF

在仓库根目录中可使用以下命令。第二个进程重新构建 RTL，并检查它从标准输入实际读取的网表。改动真值表后可用同一命令验证故障。运行时不需要 Yosys 或 ABC。

```bash
"$v" blif dut design.v > results/dut.blif
"$v" equiv-blif dut design.v < results/dut.blif
```

`COMB_EQUIVALENT` 表示全部组合输出相同。`STATE_EQUIVALENT` 比较任意共同前态的输出和下一状态。`EVENT_EQUIVALENT` 比较离散事件响应。`DIFFERENT` 说明找到了边界差异，未证明前态可达。带 `-expose-wire NAME` 时，两侧把指定的无驱动声明作为共享输入，须在报告写明。格式限制见 [BLIF 实现](../docs/rust/src/blif.md)。

## 性能定位

将 `LOGICSAT_PROFILE=1` 设置在单次调用前，标准错误会给出各阶段纳秒数。关闭该开关后再做正式端到端计时。[计时说明](../docs/rust/src/profile.md) 解释各阶段边界。批处理由 [独立驱动](../docs/tests/benchmark/test_manifest.md) 提供，`--comb --jobs 8` 只运行三组历史组合 RTL。库内运算共享、同步单元映射和时钟转换的适用范围见 [脚本说明](../docs/rust/src/script.md)。

## 证明复核

下例需要另行提供完整数据集，在 Bash 中运行，`jq` 用来从清单中选择输入。

```bash
(
  cd dataset || exit 1
  v=../rust/target/release/logicsat
  mapfile -t args < <(jq -r 'select(.id=="rtl_pairs/request_028") | .argv[1:][]' manifest.jsonl)
  "$v" prove "${args[@]}" > ../results/product.drup
  "$v" check "${args[@]}" < ../results/product.drup
  "$v" cnf "${args[@]}" > ../results/product.cnf
  "$v" drup ../results/product.cnf < ../results/product.drup
  mapfile -t ref < <(jq -r 'select(.id=="sat/divider") | .reference.cnf,.reference.drup' manifest.jsonl)
  "$v" derive "${ref[0]}" < "${ref[1]}" > ../results/divider.lrat
  "$v" lrat "${ref[0]}" < ../results/divider.lrat
)
```

`prove` 以同一状态和输入比较输出、控制与更新。通过时写出 RUP 证明。`check` 重新从原 RTL 构造公式。`equiv` 可利用加权恒等式或分段决策图独立证明，不会把这种结果伪装成已有 DRUP 文件。

## 作业和结果

```sh
"$v" -p "read_verilog -sv design.v; prep -top dut; sat -prove error 0 -verify"
"$v" -s verify.ys
"$v" eqy -j 2 -d results/comparison_run comparison.eqy
```

`EQUIVALENT` 表示组合输出在当前契约下相同，`INDUCTIVE` 表示归纳关系闭合，`EVENT_INDUCTIVE` 限于指定事件模型，`BOUNDED N` 只覆盖 N 个采样点。`COUNTEREXAMPLE` 表示找到了当前模型中的差异，`UNKNOWN` 必须保留未决。`READ` 不表示证明成功。

`-tempinduct-baseonly` 只返回 `BASE_CHECKED`，`-tempinduct-inductonly` 只返回 `STEP_PROVED`。`CONDITIONAL_INDUCTION` 保留额外前提。`read -ip-boundary mig_axis` 的 `IP_BOUNDARY` 只涉及指定接口和封装。

脚本可连续发出多条 SAT 查询，或用 `design -reset` 分隔设计。未指定寄存器初值时，单设计脚本使用自由二态初态。直接 RTL 命令要求初值或明确的初始化方案。脚本中的 `async2sync` 支持单时钟断言采样，不提供一般异步电路变换。支持的命令和边界见[脚本说明](../docs/rust/src/script.md)。

EQY 的 `-d` 默认创建新结果目录。`-m` 只准备分区或时序目标。`-b` 与 `-f` 会保留已标记任务的编号备份。`-c` 重建公式并复核匹配的 DRUP，`-P` 指定不复用的目标。时序任务重新证明。配置来自标准输入时可用 `eqy -t -`。新建配置可用 `eqy --init-config-file job.eqy top gold.v gate.v`。直接命令默认输出协议结果，`-verify` 在验证失败或未决时返回 1，`-falsify` 需要确定的反例或普通查询无解，参数或建模错误返回 2。`eqy` 命令通过返回 0、验证未通过返回 2、输入错误返回 1。外层超时或异常退出不能采信部分输出。参见[源码对照](../docs/compatibility.md)。


## 数字波形与处理器作业

用 `logicsat -s job.ys` 运行包含 `sim -clock clk -reset rst -n 80 -fst trace.fst -vcd trace.vcd` 的脚本。`sim -clock clk -scope top -r trace.fst -start 25ns -stop 100ns -sim-cmp` 在闭区间比较顶层输出。`-sim-gold` 放宽当前仿真的未知位，`-sim-gate` 放宽参考文件的未知位。参见[仿真实现](../docs/rust/src/sim.md)。

`logicsat eqy -j 8 -d run job.eqy` 可并行复核独立的状态位。带有 `sim -w` 和显式零填充的受支持结构网表可写出初始化记录。`INDUCTIVE` 表示所列端口和必要后继关系已闭合。`PARTITION_COUNTEREXAMPLE` 表示某个分区有确定的差异。`reachable=unchecked` 说明还需要单独检查从复位开始的可达性。`UNKNOWN` 不能用于判定等价或不等价。

独立 `drup` 和求解器内置 `check` 对只追加的证明共用增量复核器。带删除记录的 DRUP、DRAT 和 LRAT 沿用逐条维护子句身份的实现。详见 [RUP 复核](../docs/rust/src/rup.md)。

显式复位检查在特定的同一时钟、同一异步复位结构下，还会尝试证明可见输出是否恒定。`c post_reset_constant` 是附加诊断，只覆盖复位后各拍输出。即使它出现，`s STEP_DIFFERENCE` 和非零退出码仍表示内部状态不一致。详见 [复位和常量输出](../docs/rust/src/transition.md)。

逐拍重放有未知值时，请使用 `sat` 的 `-enable_undef`。完整的输入字面量按帧提前代入，`-unset-at` 仍然取消当拍固定。复位未写的位在单设计四态轨迹中保留声明初值或 X。该轨迹的匹配不能代替归纳。

`equiv-json` 的 `c checked dividend` 表示已在参考有效域内证明被除数可共享，随后仍需检查输出、事件与状态更新。`c potential delta feedback` 表示检测到隐式敏感组合过程存在自触发风险。此时可以保留综合关系差异，但不会发出等价成功。直接仿真及性质证明会关闭风险路径并报告信号名。详见 [组合调度](../docs/rust/src/rtl.md) 和 [网表检查](../docs/rust/src/transition.md)。

## 可选基准工具

基准驱动是单独的 Cargo 包，测试数据和独立网表不随 GitHub 源码和可执行文件分发。数据布局见[清单说明](../dataset/README.md)，可用参数和运行目录见[手动入口](../docs/tests/benchmark/test_manual.md)。只有在具备相应输入时才可执行数据集作业。

```sh
cargo build --release --locked --manifest-path tests/benchmark/Cargo.toml
tests/benchmark/target/release/logicsat-run --help
```
