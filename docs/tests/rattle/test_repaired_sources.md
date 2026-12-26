# 独立 RTL 清单与核验

[脚本](../../../tests/rattle/test_repaired_sources.py) 从项目根目录运行。它只处理本地私有副本，清单、源码和日志不随仓库分发。工作目录为 `results/rattle/repairs/`。原始输入为 `dataset/manifest.jsonl`、该清单引用的主文件和依赖、`results/rattle/sources/events.jsonl`。后者是提交 475b931 使用的原件运行记录。

## 输入与隔离

`dataset/rtl/index.jsonl` 位于修复工作目录，保存 149 个编号、原 ID、原内容哈希、相对路径和配套依赖。可编辑主文件为同目录的 `U编号.sv`。这些文件由原件逐一复制和编辑，原数据集不充当输出目录。首次准备需要本机保存的私有修复目录，单独检出代码无法还原副本。

`rows` 逐行解析 UTF-8 JSON。`digest` 直接计算原始字节的 SHA-256。`checked` 只接受原清单约定的相对文件名，读取后再次比对内容地址。`store` 在修复目录的 files 下按摘要写入独立文件，拒绝符号链接、目录偏离和同名异内容。已经存在且字节一致时可以复用。历次试验的旧内容在服务器上可能保留，运行样本由清单指定，不能按目录内文件数推算。

`prepare` 核对原始清单摘要，按原 ID 和文件名匹配 1145 条记录中未通过的 149 项，并核对索引编号、依赖和空标签。它拒绝指向原件的同一文件或未修改的副本。保留原 ID 和任务类型，用修复后的内容地址替换主文件字段，origin 同时记录两侧摘要。`write` 输出机器可读 JSONL。七份电梯设计复用同一原版显示模块。

`check_header` 去注释和空白后比较首个模块声明到第一处端口结束符。只对下列原文做确定性归一化。此检查无法覆盖非 ANSI 声明在模块体内定义的方向或内部模块连接，需结合独立编译和行为检查。

| 范围 | 允许的变化 |
| --- | --- |
| U026 至 U033 | 在参数列表前补 # |
| U048 至 U051 | DATA_WIDTH、STROBE_WIDTH 从单比特 logic 修正为 integer，避免默认 24 截为 0 |
| U078 | 以参数和直接表示编码位宽 |
| U149 | 修正内部派生层数，使叶子覆盖全部输入 |

## 验证步骤

使用与[原清单驱动](../benchmark/test_manifest.md)相同的 Rust 源码与 serde_json，重新编译时设置 `CARGO_MANIFEST_DIR="$PWD/results/rattle/repairs/tests/benchmark"`，使驱动向上两级定位独立根目录。先创建该空目录。下例假设编译好的程序名为 manifest，YOSYS 指向支持 Slang 的 Yosys 程序。

```bash
D=results/rattle/repairs
python3 -B tests/rattle/test_repaired_sources.py --lint "$YOSYS"
LOGICSAT_BIN=rattle/logicsat "$D/manifest" --sources --jobs 8 >"$D/mapped.jsonl" 2>"$D/mapped.log"
python3 -B tests/rattle/test_repaired_sources.py --verify
python3 -B tests/rattle/test_repair_behavior.py
```

`independent` 在六个线程中复用[原工具检查](test_source_audit.md)的临时目录、进程组超时和错误筛选。Icarus 以 SystemVerilog 2012 展开，Verilator 使用非致命警告，Yosys 执行层次解析、过程转换、清理和 check -assert。U100、U105 使用未打包数组端口，额外以 Slang 读取相同源码再执行相同结构检查，两个前端结果一并留存。Verilator 返回零时仍要查看诊断。

`verify` 逐项对照映射记录、独立检查与本轮清单的 ID、主文件和依赖，检查空标签以及正向回读和可见输出反相检测标志。缺失记录、错配、重复、未通过或未反相都导致失败。读取完整 Verilator 分类计数中的 UNOPTFLAT。出现该警告时即使工具退出码为零也不通过，缺失 warnings 字段时拒用旧报告。其他诊断保留原始分类并单独统计。测试台另见[定向行为检查](test_repair_behavior.md)。原件批次单独用原驱动运行，保留未解决状态，不能把两份清单串接计算通过率。
