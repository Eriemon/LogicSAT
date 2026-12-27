# tests/rattle/test_source_audit.py

复核提交 `dcded65` 的 154 个未解决源文件。先用原版程序指定 `LOGICSAT_BIN`，运行 [清单驱动](../benchmark/test_manifest.md) 的 `--sources --jobs 8`，将完整标准输出写入 `results/rattle/sources/baseline.jsonl`。本次基线有 991 项成功，其余未解决，驱动退出 1。

在仓库根运行 `python3 -B tests/rattle/test_source_audit.py /path/to/yosys`。使用 Linux 的 timeout、Icarus、Verilator 与 Yosys。

`main` 要求基线共 1145 条、未解决 ID 恰为 154 个。按 ID 与 manifest.jsonl 中无标签的 source 条目匹配，校验主文件路径，不根据新的通过情况删减分母。六个线程只处理相互独立的文件。输出 independent.jsonl 保留 ID、主文件、配套文件、三项退出状态和各自的首批诊断。

`audit` 在临时目录按顺序写入未经改动的源字节，只接收清单内内容寻址的 .v 和 .sv 文件。先核对文件名与内容，再调用 Icarus 的 SystemVerilog 空目标展开、Verilator 静态检查、Yosys 的层次展开、过程转换、清理和 check -assert。工具看到的 unit0.sv 是主文件，之后依次是原始 support。三项均不运行候选自带的测试脚本。

`check` 用参数数组启动命令。GNU timeout 管理整组进程，12 秒后终止，额外等待 2 秒后强制结束。超限单列 timeout，工具不可用时中止审计。独立工具能读入一份设计不能说明它只有一个合法驱动或一个稳定值。最终通过条件仍是原清单的完整映射与负例检查。

原始 154 项的历史审计仍使用原有的全警告、非致命配置。检查器从完整标准错误与标准输出中统计每类以 `%Warning-类别:` 开头的诊断，写到 `verilator.warnings`，再单独截取人读摘要。空字典代表没有匹配到分类警告。diagnostics 字段按出现顺序保留全部警告和错误首行，包括类别、源文件、行列号与诊断文字。

修复副本传入 module_files 时，Verilator 改用同名模块文件的完整路径列表，命令为 `verilator --lint-only -Wall`。不传任何忽略或降低严重程度的参数。Icarus、Yosys 继续读取内容地址核对过的未拆分副本。原件审计与修复副本审计分别报告，不能互相替代。

## 单文件输入

DATA 使用 [JSON 读取器](../benchmark/test_dataset_json.md) 提供的进程私有目录。将 1145 份无标签原件与迁移前的审计记录按原顺序一一对照，要求每个位置的源码内容地址一致，保留重复源码的不同任务。只有全部吻合后才用新编号筛选原先未通过的 154 项。
