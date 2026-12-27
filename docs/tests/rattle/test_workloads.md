# 全清单耗时和阶段分析

[程序](../../../tests/rattle/test_workloads.py) 在 Linux 项目根目录运行。输入来自预先核对的原始和独立修复清单，要求命令行参数及本机路径可信。结果目录为 `results/rattle/acceleration/`。将本轮之前的 Rattle 程序保存为 baseline，将待测程序保存为 column，Rust 取本项目发布的静态链接版本。三者均为独立命令行程序。

## 工作流程

1. 使用[原清单驱动](../benchmark/test_manifest.md)按相同参数和线程数分别运行三版。all 使用带标签清单，original 使用 --sources，repairs 以 LOGICSAT_GROUP=repairs 搭配 --sources 运行同一驱动。将结果按 `组名-版本-inline.jsonl` 保存。原件含预期未完成来源，要核对具体集合。
2. `taskset -c 8-15 python3 -B tests/rattle/test_workloads.py baseline` 和 column 分别生成 profile 文件。
3. `taskset -c 7 python3 -B tests/rattle/test_workloads.py column --repeat` 单核交错重测低加速组。只给探查阶段设置 LOGICSAT_PROFILE，正常计时不设。脚本只读数据集，试验版本名对应独立结果目录中的程序文件名。

## 采集内容

`records` 读取 JSONL。`read_batch` 校验各组记录数和 ID 唯一性。`accepted` 对带标签任务使用 matches，对无标签使用 verified。原件和修复版用组名加 ID 作为键，同 ID 不覆盖。

`profile` 使用六个工作线程，每次以新进程在相应数据集目录执行。call 记录命令、返回码、输出长度和 SHA-256，并从标准错误提取纳秒阶段计数。blif 按源文件和配套文件顺序导出，成功后把字节流送到另一个进程回读。边界证明另走 check。附带映射任务也采集。这里的计时不含反相负例，实际完整验收由清单驱动处理。分阶段开关固定通用引擎，不能用来估算快速路径和进程启动耗时。多个线程的阶段耗时之和不能解释为批次墙钟。

`main` 在重复计时前只看最初的旧 Rattle 与 Rust 数据。两侧均通过且 Rust 耗时不超过旧版的 1.35 倍时选入。一次筛选固定名单，避免根据候选结果改动分母。默认共 1991 个清单位置。三版比较的 328 个目标使用相同 CPU、相同参数和清单验收规则。

`repeat` 用原驱动选定任务并按完整 ID 提取唯一记录。前缀可能同时命中其他 ID，只取当前任务自身的 elapsed_us。按三个程序的六种排列各执行一轮，之前先预热。任何退出状态错误、缺失 ID 或未通过都会中止。每条记录保存原始微秒数与各自中位数。额外三十轮复测保存在单独文件，不能替换六轮数据。

## 对短任务补充同核测量

`paired_group` 通过 --paired all、--paired original 或 --paired repairs 分别调用。启动时绑定 8 至 15 号 CPU，每个工作线程进一步固定在其中一个 CPU 上。分组按清单次序轮转，同一个 ID 的所有程序始终在同一 CPU 上执行。独立任务之间可以并行，单个任务内部串行。基线和 Rust 首轮均验收成功且耗时都不超过 500000 微秒的条目参加。先各热身一次，然后三次轮换首位，每个程序恰好各占一次首、中、尾位置。更长的任务保留完整批次数据，不用短任务测量代替。输出 paired-组名-版本-inline.jsonl，包括每个 ID 所在 CPU、每次采样和中位数。

`--paired` 和 `--repeat` 互斥。后者固定同一个逻辑 CPU，按六种顺序运行。两个实验都启动现有清单驱动，独立进程不读取历史结果或预期标签，驱动读取并核对状态。阶段计时、批次墙钟、每项中位数采用各自的分母，不能叠加。

## 单文件输入

profile、repeat 和 main 使用 inputs 按组还原临时数据。paired_group 在启动工作线程前准备好该组目录。repeat 调用 results/rattle/json-build/release/logicsat-benchmark 并传递 LOGICSAT_INPUT_DIR，避免逐样本重复解码。read_batch 明确拒绝没有 LS 编号的旧批次。新 profile、repeat、paired 结果使用 -inline 后缀，避免覆盖旧结果。
