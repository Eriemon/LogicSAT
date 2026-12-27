# 组合设计短任务计时

[程序](../../../tests/rattle/test_short_cases.py) 使用 Linux 单核亲和性、已有 JSON 读取器和四工具验收逻辑。命令中的三个文件依次为 Rattle 发布版、本次优化版和同版本 Rust musl。最后一个参数为新结果路径，已存在的文件不会被覆盖。

```sh
B=results/releases/v1.1.0/bin
D=results/rattle/short-cases
taskset -c 2 python3 -B tests/rattle/test_short_cases.py \
  "$B/logicsat-rattle-linux-x86_64" "$D/shallow" \
  "$B/logicsat-linux-x86_64-musl" "$D/shallow-cli.jsonl"
```

`main` 要求只绑定一个逻辑 CPU。从 dataset/logicsat-dataset.json 展开全部 506 对独立组合 RTL，保留命令、顶层和严格未定义选项。FOCUS 是上轮四工具测试里 Rattle 中位数慢于 Rust 的七个 ID，只用于提高复测轮数。程序先记录输入及三个程序的 SHA-256。两种模式每版分别预热一次并计时 12 轮。任一模式慢于或等于 Rust，或比旧 Rattle 慢超过 3%，就进入复测集。普通复测 36 轮，七个重点任务和启动对照各 120 轮。复测记录带 recheck 标识，保留原始测量结果。

`measure` 把已经核对的两份源文件写入同一临时目录，分别命名为 gold.sv、gate.sv，写入不计时。每次计时启动全新进程并使用独立会话，标准错误与输出合并，命令尾保留 -verify。按三个程序的六种执行顺序轮换，避免总由某个程序先读文件。original 使用与原四工具测试相同的 Python 超时等待。blocking 使用阻塞等待，由外部报警限制挂起。两种方式均核对退出码、结论和必要的反例输出。启动对照仅执行 --version，用于估计固定成本，不从任何样本中扣除。

`cpu_us` 返回当前进程已经回收的子进程的用户态与内核态 CPU 时间之和。单个工作进程严格串行，因此相邻读数之差可归于本次启动。每条 us 记录的数值依次为墙钟微秒和子进程 CPU 微秒，med 为两列各自的中位数。两者之差还含父进程和调度时间，不能单独解释成求解耗时。
