# 同一物理核上的两版对照

在 Linux 上以 taskset 同时指定每个物理核的两个逻辑线程，例如 server_6 使用 `taskset -c 8-15,32-39 python3 -B tests/benchmark/test_contention.py OLD_DRIVER NEW_DRIVER OLD_SOLVER NEW_SOLVER OUT --rounds 100`。只跑修复版时追加 `--group repairs`。两边传相同程序可测环境偏差。驱动应分别在自己的源码树构建，指向同一份内联数据。

`siblings` 读取当前进程允许的逻辑 CPU，按 thread_siblings_list 分组。每组必须选中两条逻辑线程，各取一条组成两套对照 CPU。未成对时直接报错。主机配置保持不变。

`run` 在独立父进程内限定本次调用的 CPU，复用 [batch](test_parallel_batches.md) 的外部计时、退出码和数量检查。记录资源计数差值，nv 和 ni 分别表示子进程树的自愿和非自愿上下文切换。共享的 test_parallel_batches.pressure 尝试读取全机 CPU 压力 some 的累计微秒差，异常时为 null。它包括同一时间的其他程序，不含结果解析阶段，不能作为本任务独占的等待时间。

`main` 按四轮一组交换核组，两边在同一个组都结束后才进入下一组。保留每次输出和开始时间，除 elapsed_us 外的完整记录应严格一致。结果目录必须不存在。inputs.json 记录核组、轮数和程序与数据集摘要，timings.jsonl 逐条刷新计时。P95、P99 按同一负载分别取整，避免混淆单项时间和整批墙钟。

## 缺页与系统压力的范围

`test_parallel_batches.pressure(kind)` 对 cpu、io、memory 分别读取 some 总数。run 透传共享 batch 记录的三类压力差值，单位微秒，对应 psi_us、io_psi_us 和 memory_psi_us。也记录当前父进程已回收子进程树的次缺页 minor 和主缺页 major。压力值按主机共享，三个指标可能重叠。缺页次数并不能换算为确定的阻塞时间。采集位于 batch 的原始墙钟计时之外。
