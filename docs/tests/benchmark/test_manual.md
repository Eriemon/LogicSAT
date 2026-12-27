# 手动运行入口

## 实施计划与边界

`tests/benchmark/Cargo.toml` 保留原有批量驱动作为默认目标，增加 `tests/benchmark/test_manual.rs` 的独立二进制 `logicsat-run`。复用现有的 `serde_json`、`rust/target/release/logicsat` 和 `logicsat-benchmark`。仅在选定服务器使用 `results/manual/` 编译与保存结果。保留 `results/priority_checks/` 下的验收原件和历史日志。不更改求解器、测试清单或判定规则。

1. 从已核对的 `results/priority_checks/proofs.jsonl` 读取编号、顶层、主文件和依赖。默认单例用 `results/independent/cells/` 的原始网表和任意对应初态。仅显式录入的复测模式读取初态策略和参考形式，输出必须来自新子进程。
2. 从 `results/standards/eqy/examples/picorv32/` 复制四个输入到每轮的新目录，支持指定线程、重复次数和可选剖析。外部 EQY 只在显式选择时运行。批量模式调用原驱动并保留各阶段退出码。独立比较允许按编号筛选。
3. 在服务器核实参数拒绝、单例正反结果、过滤器、批量小样本和运行目录隔离。完整批量与正式跑分留给操作者。命令附在 `rust/README.md` 和本文。

## 操作方式

在已配置服务器的项目根目录运行。`case` 的默认条件是任意对应初态，`refs` 默认复现输入条件。无需再从内容散列查找文件名。

```bash
run=./results/manual/release/logicsat-run
"$run" --help
"$run" case D0640
"$run" case D0640 --repeat 3 --init aligned
"$run" case D0464 --init recorded
"$run" pico -j 8 --repeat 3
"$run" pico -j 8 --profile
"$run" bench comb --prefix rtl_pairs/request_015 -j 2
"$run" refs --prefix D0640
```

`bench labeled` 执行 697 条有预期记录，`bench comb` 单独覆盖其中的 506 条组合记录。`bench sources` 针对 1,145 份候选做映射复核和故障检出，`bench all` 顺序运行 labeled 与 sources。`refs` 是 977 项独立网表比较。`--prefix` 在清单驱动中匹配清单 ID，在独立比较中匹配 D 编号。`bench all` 不接受过滤器。选择 `pico --engine eqy` 时必须通过 `EQY_BIN` 指定外部程序，默认运行 Rust。更完整的设备路径和命令位于私有工作区的 `results/manual/README.md`。

## 实现

- `parse` 识别四个子命令，检查各自参数及组合。线程数限定为 1 至 64，重复次数必须为正。重复参数、未知参数、把外部工具和 Rust 剖析同时启用都会在启动前报错。
- `select` 逐行读取 `results/priority_checks/proofs.jsonl`。只接受互异且符合 D 加四位数字的编号。`case` 精确匹配，`refs` 按前缀匹配或全部选取。不存在的编号不创建成功记录。
- `reference` 选择顶层、源文件及配套模块，解析为 `dataset/files` 中的普通文件，按原顺序传入。`aligned` 与 `zero` 固定用独立 cells 网表。`recorded` 读取各项的 `mode`、`reset` 和 `form`，复用细化前或折叠参考与对应初始条件。所有参数使用进程参数数组，只传当前证明所需输入。历史结论和反例不参与判定，不在一次失败后自动放松初态。
- `run` 通过构建时清单目录定位项目，创建带时间和进程号的独占目录。`invoke` 负责每次子进程。PicoRV32 只复制配置、两份设计和初始化文件，子进程在独立目录生成 `run/status` 和 VCD，避免向参考目录写入。计时起点位于输入准备之后，包含子进程与输出收集，不包含父进程写日志的时间。每轮都启动新进程。`--profile` 仅向该子进程传递环境开关。
- `refs` 使用原子游标领取下一项，互斥写入 `runs.jsonl`。每条记录含编号、输入策略、实际参数、墙钟和退出状态，可按编号查阅，完成顺序不固定。其他模式按顺序执行，`pico` 或底层批量驱动自行处理线程预算。某项不等不会阻止其余任务执行。
- `main` 返回汇总退出码。原始非零值保留。零退出还要匹配所请求的证明范围，PicoRV32 必须同时给出成功结论和 `PASS` 状态文件，清单驱动必须有统计和非空输出。缺失结论、参数错误或 I/O 错误均返回非零。只有串行多轮全部成功才报告中位数。批量作业的 `exit_zero` 表示子进程数量，具体样本数从各批次 JSONL 和驱动统计读取。

## 当前核对

服务器只做了 18 项入口与小样本检查，覆盖任意前态、零初态、显式复位、未定义输入拒绝、无效参数、单条清单过滤、独立参考过滤、实际 Rust PicoRV32 作业及重复运行隔离。检查了 977 条记录所需的原始和选定参考、971 份唯一 RTL 文件与清单摘要。原驱动和产品二进制摘要均与验收一致。完整批量和外部 EQY 正式计时由操作者按需启动，当前核对记录保存在 `results/manual/smoke.json` 与 `results/manual/validation.json`。

## 单文件输入

case 和 refs 模式在创建运行目录前调用 [inputs::directory](inputs.md) 启动 JSON 输入适配。reference 使用同一临时目录的 files 子目录验证配套输入，独立网表路径仍来自原结果树。bench 将选择交给批量驱动，pico 的公开用例不依赖私有 JSON。
