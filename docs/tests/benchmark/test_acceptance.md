# 固定驱动与版本配对

在 Linux 的项目根目录执行 `taskset -c 12-15 python3 -B tests/benchmark/test_acceptance.py RUST_BASE RUST RATTLE_BASE RATTLE OUT`。四个程序来自不同文件，不要求版本字符串唯一。OUT 必须为新目录。主程序在导入驱动前用 frozen 核对锁中的输入、JSON、计时器、回放和绘图脚本，用 identify 绑定二进制摘要。在合并结果前再次检查，任何漂移均不能得到完成记录。

worker 为每个进程指定一个逻辑 CPU，按下标轮转均分案例。同一案例四个程序共享相同输入和选项。每两轮随机排列后反序，保留第一个预热及之后 31 次正式调用。通过冻结驱动的 measure 实际启动和回收新进程，计时禁用内部分析。不按速度选取、删样或复测替换。单项失败中断验收，只有完整运行才生成 measurements.jsonl。

profile 在计时之外分别使用默认环境和 LOGICSAT_PROFILE=stages 调用新程序，要求 stdout 逐字节、退出码相同并通过原始验收，再抽取阶段计数和 main_ns。profiling 包含插桩本身，不能从该数字反推墙钟。正式结果只取关闭计时器的外部调用中位数。
