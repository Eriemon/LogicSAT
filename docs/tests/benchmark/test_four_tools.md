# 四款工具的全组合测试

[计时程序](../../../tests/benchmark/test_four_tools.py) 读取 [内联数据集](test_dataset_json.md)。先在项目环境准备 EQY 和 Yosys，再从仓库根执行 `taskset -c 12-23 python3 -B tests/benchmark/test_four_tools.py results/rattle/launch-balanced/indexed 0 514`。完整运行分成公开检查和数据集组合设计两个群体。输出目录 results/rattle/launch-balanced/inline-indexed 下每个任务一个结果，存在同名结果则拒绝覆盖。合并按三位下标排序的 job 文件即可得到 inline.jsonl。

`cases` 枚举四个公开顶层的正常与注错版本，再从 JSON 的原件中提取全部 506 对 kind 为 comb 的等价检查，核对唯一性、来源文件和选项。三条时序反例、归纳、映射、单文件及非等价任务使用各自的全清单测试。没有按性能或能否通过参考工具预筛选。

`commands` 给两个 LogicSAT 同样的输入与验证选项，保留 237 对的未定义值和输入已定义选项。公开故障只在候选端定义宏。EQY 使用单线程 SAT 策略，深度 1。每个顶层使用相同的 group * 配置。Yosys 准备两端时先展开层次，防止暂存顶层时丢失子模块。两端对所有任务使用 memory_map 与 opt_clean 消除无法直接导入的 ROM。随后构建 miter，要求 trigger 为零。不同工具对 X 的语义可能不同，失败不能解释为已证明不等。

`valid` 核对退出码和结论。EQY 须有状态文件，反例还须有基例模型。Yosys 反例须显示 trigger=1。LogicSAT 必须有唯一状态，反例还须报告第一帧等宽的不同输出。仅在清单开启严格 X 检查时允许 x 文字。原有固定输入重放另行保留。

## 计时与子进程

Linux 上使用 Python 3.10 或更新的项目环境，需支持 setsid、memfd_create 和 pidfd_open。每个案例在自己的临时目录运行。`measure` 创建匿名输出文件，`capture` 用 posix_spawnp 直接启动工具，标准输出和标准错误重定向到同一文件。自启动调用前到进程回收并读完输出为止计算 ms，包含建立进程、执行、等待、读取调度计数和输出。四款工具都采用同一方式。解析和检查输出在计时结束后进行。保留每次未通过的诊断末尾和退出码。

pidfd 供 poll 阻塞等待退出，避免 Python 的定时轮询。超时后 `stop_session` 暂停主组，回收本次私有会话内 EQY 另建的进程组和主组。由 wait4 回收直接子进程。spawn_ms 和 exit_ms 均从启动前起算，cpu_ms 来自 wait4，含直接子进程及其回收的子孙进程。queue_ms 来自回收之前的 /proc/PID/schedstat，仅统计直接子进程可运行时的排队，读不到时留空。这些耗时可能重叠，不能相加。preemptions 为非主动切换次数。

## 调度与验收

`main` 先收集输入，再按 CPU 集合启动最多 12 个独立进程。`pin_worker` 从队列领取一个独占的工作进程编号对应的逻辑核，子进程继承其亲和性。共享主机上的其他程序仍可能占用该核。`run` 在工作进程内切换到独立案例目录，完成时恢复原目录。结果以独占创建方式写入，防止覆盖。

`benchmark` 按案例序号及轮次轮换四工具的启动次序。同一案例串行运行，全部组统一预热 1 次，再正式计 31 次。公开检查单次上限 90 秒，数据集上限 120 秒。工具首次未通过即停止该工具在该项上的剩余轮次，完整保留失败，不把失败或超时伪装成中位数。其他工具继续完成。所有样本有效才对随后 31 个耗时取中位数。每项记录 CPU、二进制大小与摘要、测量计划和全部实际调用。

Rust 和 Rattle 分别放入结果目录中的 logicsat-linux-x86_64-musl 和 indexed。按编号排序合并全部 514 个 job 文件为 measurements/inline.jsonl，另保存两版三组独立验收结果。历史 case-context 下的 5/9 次数据单独保留。
