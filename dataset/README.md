# LogicSAT Benchmark

本目录说明私有回归集的格式和验收口径。仓库提供[批量驱动](../tests/benchmark/)和[可直接运行的公开样例](../docs/tests/complex_rtl/README.md)，不分发第三方输入、清单或原始日志。

具备相应输入时，在本目录放置一份 UTF-8 `manifest.jsonl` 和一层 `files/`。每行一个任务。文件名为内容的 SHA-256 十六进制值和扩展名。保留前一清单的 1,452 个 ID，追加 390 条组合配对后共 1,842 条。保留 2,077 个既有文件，并从 16 条候选各自的原任务目录恢复两份共享 RTL。共 2,079 个文件，12,900,248 字节。原始资料和授权记录留在私有备份，不公开数据。

## 任务与验收

| 主任务 | 记录数 | 判据 |
| --- | ---: | --- |
| `equiv` | 509 | 506 对组合电路及 3 条时序负例。387 项预期等价，122 项预期有反例 |
| `induct` | 35 | 20 项状态关系，15 项离散事件响应 |
| `prove` | 4 | 同状态下的更新边界与独立证书复核 |
| `blif` | 147 | 144 项有实际逻辑映射，3 项只有连接和常量。均须检出翻转输出的负例 |
| `ip_boundary` | 1 | `migsdram` 到 `mig_axis` 的 67 个接口端点，未验证 IP 内部 |
| `sat` | 1 | 重新求解除法器 CNF 并校验证书 |
| `source` | 1,145 | 来自 257 个 CVDP 任务的未配对候选，保留 ID 和来源。使用 `--sources` 独立运行，不混入带标签统计 |

697 条可运行记录中不再有只执行 `read` 的任务。顶层和依赖可以出现在不同记录中，因此记录数不等于独立设计对数。预期反例只有确实检出差异时才符合预期。

## 组合 RTL 专项

| 组 | 唯一有序设计对 | 预期等价 | 预期反例 | 语义 |
| --- | ---: | ---: | ---: | --- |
| `rtl_pairs` 中的组合任务 | 116 | 115 | 1 | 原二态模型 |
| `boolean_extra` | 153 | 128 | 25 | 原二态模型 |
| `boolean_generated` | 237 | 144 | 93 | 输入确定，两侧内部 X 严格比较 |
| 合计 | 506 | 387 | 119 | 原始组合请求，涉及 677 份不同源文件 |

前两组使用原始二态对照。例如 `rtl_pairs/request_132` 显式比较 X 值，默认二态下得到反例，启用 `-enable_undef -set-def-inputs` 后两侧等价。统计时以原始参数为准，不能跨模式解读这一反例。第三组统一加入 `-enable_undef -set-def-inputs`，不会把明确写出的 X 静默置零。每组都保留原来的审定标签，只有独立驳回或证实义务才与标签对照。生成记录另有 25 对在历史前端阶段被拒绝，2 对接口不同，不计入上述 237 对。未配对的 CVDP 静态源码也不计入 506。

## 原先的 154 项读取记录

- 7 条主任务直接比较两侧输入。包括一条跨版本 PicoRV32，两条跨仓库 skidbuffer 双向记录、一条 RAM 绑定对照，以及三条关联已有变体的任务。两条 skidbuffer 记录代表同一对设计。相同有效逻辑仅有时间单位变化的 afifo 不算独立候选。
- 其余 147 条使用原生网表映射。前述 7 条也在 `mapping` 中登记这一检查。这样可以按相同口径核对所有 154 个顶层，汇总时仍只计算各自一条记录。
- 映射器从输出和更新边界生成最多四输入的 LUT，独立进程重读网表并核验每个驱动。另一次执行翻转一个实际输出，要求准确报告差异端点。组合、状态更新和事件模型分别计数。`xsddelay`、`axi3reorder`、`axilite2axi` 的默认数字配置只涉及连线和常量，标为 `wiring`。
- `axis_ram_switch` 的 `int_cmd_tid` 和 `usb_cdc_core` 的 `ep2_tx_stall_w` 显式作为两侧共享的自由输入。该结论只覆盖所列外部接口，不能消除原 RTL 的未驱动警告。

## 清单字段

| 字段 | 约定 |
| --- | --- |
| `id`、`family`、`name` | 稳定标识、来源组和原名称。同名顶层以仓库路径区分 |
| `task`、`top` | 测试目的和顶层，公式与未配对源码顶层可为空 |
| `argv` | 从 `dataset/` 出发的参数数组。直接传递，不拼成 shell 命令。两侧文件用 `--` 分隔，头文件为 `-I=逻辑名称=相对文件` |
| `expect` | 主任务期望类别，只有驱动使用。映射的输出、状态、事件和纯连线分别为 `mapped_comb`、`mapped_state`、`mapped_event` 和 `wiring` |
| `comparison` | 原读入记录的配对方法、契约、关联 ID、外部来源、自由线或不采用同名候选的原因 |
| `mapping` | 有独立主任务时附加的网表对照，要求 ID 一致，主任务和附加检查都通过才算匹配 |
| `reference` | 可选的原公式与历史证书。旧证明只针对对应的原公式 |
| `origin` | 原始参数、来源、旧模式、补充依赖。`read_argv` 保留原先读入方法。`catalog_status` 只是历史标签 |
| `file` | 静态源码。`argv=[]` 且 `expect=null` |

## 运行已配置的数据集

在仓库根目录先完成 [Rust 产品构建](../rust/README.md)。以下命令要求已有清单和所需输入。离线构建还需预先缓存锁定依赖。

```bash
mkdir -p results
cargo build --manifest-path tests/benchmark/Cargo.toml --release --locked
bench=tests/benchmark/target/release/logicsat-benchmark
"$bench" --comb --jobs 8 > results/combination_run.jsonl
"$bench" --jobs 4 > results/benchmark_run.jsonl
"$bench" large/YosysHQ/picorv32/picorv32
"$bench" interfaces/ZipCPU/wb2axip/axi_addr
```

`--comb` 选出上述三组组合电路，`--jobs` 指定并发进程数，默认 1，输出按清单顺序排列。可选位置参数是 ID 前缀。每行回执保留实际结果、预期、是否匹配、用时、摘要和诊断。退出码 0 表示全部符合预期，1 表示有不一致，2 表示清单、筛选或执行出错。详见[驱动设计](../docs/tests/benchmark/test_manifest.md)。

单独执行 `blif` 只导出网表。要从清单选一条并完成网表核验，可以在服务器根目录使用以下 Bash 命令。`jq` 只用于读取 JSON。

```bash
(
  cd dataset || exit 1
  mapfile -t args < <(jq -r 'select(.id=="interfaces/ZipCPU/wb2axip/axi_addr") | .argv[1:][]' manifest.jsonl)
  v=../rust/target/release/logicsat
  "$v" blif "${args[@]}" > ../results/axi_addr.blif
  "$v" equiv-blif "${args[@]}" < ../results/axi_addr.blif
)
```


## 全清单运行

不带过滤器时，批量驱动执行 697 条有标签任务。另用 `--sources` 执行全部 1,145 条未配对候选。两者按 ID 取不相交并集覆盖 1,842 条，`--comb` 是组合专项复测。候选检查包含按层级深度确定顶层、BLIF 正向复核和输出反相后的负例。由于缺少独立参考，原有 `expect` 保持空值。详细行为见 [批量驱动](../docs/tests/benchmark/test_manifest.md)。


## CVDP 支持文件

`source` 的 `file` 指向候选主文件，`support` 可选列表中的依赖也放在 `files/`。每个依赖的原始相对路径和内容标识记录在 `origin.context_files`。显示转换模块用于任务 0111 的 8 条候选，乘法模块用于任务 0137 的 8 条候选。输入集未引入其他候选的实现。两端对相同的输入列表检查，原件仍保留 `expect=null` 和空参数数组。
