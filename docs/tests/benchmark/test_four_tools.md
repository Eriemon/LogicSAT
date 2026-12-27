# 四款工具的全组合测试

[计时程序](../../../tests/benchmark/test_four_tools.py) 读取 [内联数据集](test_dataset_json.md)。先在项目环境准备 EQY 和 Yosys，再从仓库根执行 `taskset -c 8-23 python3 -B tests/benchmark/test_four_tools.py results/rattle/acceleration/indexed 0 514`。完整运行分成公开检查和数据集组合设计两个群体。输出目录 results/rattle/comparison/inline-indexed 下每个任务一个结果，存在同名结果则拒绝覆盖。合并按三位下标排序的 job 文件即可得到 inline.jsonl。

`cases` 枚举四个公开顶层的正常与注错版本，再从 JSON 的原件中提取全部 506 对 kind 为 comb 的等价检查，核对唯一性、来源文件和选项。三条时序反例、归纳、映射、单文件及非等价任务使用各自的全清单测试。没有按性能或能否通过参考工具预筛选。

`commands` 给两个 LogicSAT 同样的输入与验证选项，保留 237 对的未定义值和输入已定义选项。公开故障只在候选端定义宏。EQY 使用单线程 SAT 策略，深度 1。公开仲裁器及数据集顶层合组。Yosys 准备两端时先展开层次，防止暂存顶层时丢失子模块。带已定义输入选项及除法器使用 memory_map 与 opt_clean 消除无法直接导入的 ROM。随后构建 miter，要求 trigger 为零。不同工具对 X 的语义可能不同，失败不能解释为已证明不等。

`valid` 核对退出码和结论。EQY 须有状态文件，反例还须有基例模型。Yosys 反例须显示 trigger=1。LogicSAT 必须有唯一状态，反例还须报告第一帧等宽的不同输出。仅在清单开启严格 X 检查时允许 x 文字。原有固定输入重放另行保留。

`measure` 在配置完成后启动私有进程会话，计至输出完全读回。公开上限 90 秒，数据集每次 12 秒。`stop_session` 停住主进程组，识别同一私有会话内由 EQY 另建的 make 进程组并回收，随后回收主组。只处理本次计时任务。首轮曾出现超时工作进程残留，已清理，旧采样整批弃用。最终以 inline.jsonl 为准。

`main` 将选定区间加入队列。worker 为每个工作线程分配一个固定 CPU，run 创建单次临时目录并保存结果，benchmark 对同一任务串行轮换工具。公开组一次预热后计七次，数据集一次预热后计三次。预热或正式轮次未通过都不计算该工具中位数，其他工具继续。保留每轮用时、程序哈希、退出码、CPU 和失败诊断。原始输入只临时展开。
