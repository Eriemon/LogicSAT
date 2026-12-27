# 独立 RTL 清单与核验

[脚本](../../../tests/rattle/test_repaired_sources.py) 从项目根目录运行。它只处理本地私有副本，清单、源码和日志不随仓库分发。工作目录为 `results/rattle/repairs/`。原始输入为 `dataset/manifest.jsonl`、该清单引用的主文件和依赖、`results/rattle/sources/events.jsonl`。后者是提交 475b931 使用的原件运行记录。

## 输入与隔离

`dataset/rtl/index.jsonl` 位于修复工作目录，保存 149 个编号、原 ID、原内容哈希、相对路径和配套依赖。可编辑主文件为同目录的 `U编号.sv`。这些文件由原件逐一复制和编辑，原数据集不充当输出目录。首次准备需要本机保存的私有修复目录，单独检出代码无法还原副本。

`rows` 逐行解析 UTF-8 JSON。`digest` 直接计算原始字节的 SHA-256。`checked` 只接受原清单约定的相对文件名，读取后再次比对内容地址。`store` 在修复目录的 files 下按摘要写入独立文件，拒绝符号链接、目录偏离和同名异内容。已经存在且字节一致时可以复用。历次试验的旧内容在服务器上可能保留，运行样本由清单指定，不能按目录内文件数推算。

`prepare` 核对原始清单摘要，按原 ID 和文件名匹配 1145 条记录中未通过的 149 项，并核对索引编号、依赖和空标签。它拒绝指向原件的同一文件或未修改的副本。保留原 ID 和任务类型，用修复后的内容地址替换主文件字段，origin 同时记录两侧摘要。`write` 输出机器可读 JSONL。七份电梯设计复用同一原版显示模块。

`check_header` 去注释和空白后，从原件构造预期的首个模块声明，再与独立副本的完整声明比较。下列变更只适用于表中编号，不能任意增删或重排端口。非 ANSI 声明在模块体内定义的方向和内部连接仍需结合独立编译与仿真检查。

| 范围 | 允许的变化 |
| --- | --- |
| U007 至 U011 | 在 finalize_id 后依次增加 completion_valid、completion_rw 和 DATA_WIDTH 位的 completion_data 三个寄存输出 |
| U026 至 U033 | 在参数列表前补 # |
| U048 至 U051 | DATA_WIDTH、STROBE_WIDTH 从单比特 logic 修正为 integer，避免默认 24 截为 0 |
| U078 | 以参数和直接表示编码位宽 |
| U089 | 删除未进入内部训练序列的两个有符号四位输入 a、b |
| U112 | 按 NUM_INTERRUPTS 与 ADDR_WIDTH 推导 BUS_WIDTH，pwdata 和 prdata 共用该宽度 |
| U149 | 修正内部派生层数，使叶子覆盖全部输入 |
| U169 | 保持方向和位宽，将顶层输出 interrupt 改名为 irq |

## 验证步骤

使用与[原清单驱动](../benchmark/test_manifest.md)相同的 Rust 源码与 serde_json，重新编译时设置 `CARGO_MANIFEST_DIR="$PWD/results/rattle/repairs/tests/benchmark"`，使驱动向上两级定位独立根目录。先创建该空目录。下例假设编译好的程序名为 manifest，YOSYS 指向支持 Slang 的 Yosys 程序。

```bash
D=results/rattle/repairs
python3 -B tests/rattle/test_repaired_sources.py --lint "$YOSYS"
LOGICSAT_BIN=rattle/logicsat "$D/manifest" --sources --jobs 8 >"$D/mapped.jsonl" 2>"$D/mapped.log"
python3 -B tests/rattle/test_repair_behavior.py
python3 -B tests/rattle/test_repaired_sources.py --verify
```

`independent` 在六个线程中复用[原工具检查](test_source_audit.md)的临时目录、进程组超时和错误筛选。Icarus 以 SystemVerilog 2012 展开，Verilator 按同名模块文件执行严格的 `--lint-only -Wall`，Yosys 执行层次解析、过程转换、清理和 check -assert。U100、U105 使用未打包数组端口，额外以 Slang 读取相同源码再执行相同结构检查，两个前端结果一并留存。Verilator 返回零时仍要查看诊断。

`verify` 逐项对照映射记录、独立检查与本轮清单的 ID、主文件和依赖，检查空标签以及正向回读和可见输出反相检测标志。behavior.jsonl 必须恰好覆盖全部编号，文件摘要与当前清单一致，scope 必须是 top，每项至少有一次有效检查并通过。子模块记录不替代顶层。缺失记录、错配、重复、未通过或未反相都导致失败。Verilator 必须退出为零、模块列表非空且全部警告分类计数为空。历史报告缺失 modules 或 warnings 字段时不能作为严格检查结果。测试台另见[定向行为检查](test_repair_behavior.md)。原件批次单独用原驱动运行，保留未解决状态，不能把两份清单串接计算通过率。

## 可复核的编译单元

`module_files(row)` 只适用于本批按行声明、在行首结束的 SystemVerilog 模块。每个候选在 `results/rattle/repairs/dataset/modules/U编号/` 独占一个目录。模块名来自声明，按 endmodule 所在行切分，开头注释和文件尾字节均保留。声明与结束符数量不符、重名、符号链接、输入哈希异常或回拼失败即中止。输出已经存在时只允许原地更新独立普通文件。该函数不会在原数据集写入。

同一来源的模块按声明顺序回拼并与未拆分副本逐字节比较。主文件和每个配套文件单独执行这一检查。传给 Verilator 的文件列表顺序记录在 lint.jsonl 的 modules 字段。不得仅编译顶层、删除未引用的模块或为临时文件名增加例外。当前 149 项包含 245 个模块文件实例。未来遇到跨文件宏作用域或不同的模块排版时需要重新检查切分条件。

严格检查失败时保留 mapped.jsonl 和 behavior.jsonl 的独立结果。只要一条警告仍在，最后的 --verify 都返回非零。复测前要先准备输入并重新生成独立检查和映射结果。
