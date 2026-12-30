# 固定上轮回退名单的配对复测

在 server_6 的实验根目录运行 `taskset -c 0-7 python3 -B tests/benchmark/test_paired_cost.py HISTORY PRIOR BASE CANDIDATE OUT --extra LS-1636`。HISTORY 为同一宿主上轮 product 目录，PRIOR 是当时的历史对照，BASE 是当时的被测二进制，CANDIDATE 为新程序。首次复现时 CANDIDATE 也使用 BASE。OUT 必须尚不存在。运行前核对八个逻辑 CPU 对应八个物理核。

select 使用冻结的 cases 和 read_run 检查历史输入顺序、两批 CPU 集合及二进制摘要。保留 previous 和 previous-cross 中 Rattle 墙钟中位数都高于历史基线的全部案例。额外项和原名单独立标记，不影响入选。冻结锁和原始程序内容必须与前后记录一致。

main 在每个 CPU 的临时目录中准备四个等长路径，随核心轮换，包含两份完全相同的 PRIOR。调用前后核对摘要。collect 绑定 CPU，把任务顺序打乱，逐项写入临时输入。每两轮打乱程序顺序后反序，保持四个程序使用相同输入和验证选项。每程序独立预热一次，正式执行 31 次。调用原始 measure，记录创建耗时、退出通知、总墙钟、子进程 CPU、调度排队、次缺页和退出码。次缺页从 getrusage 的进程差值获得，采集位置在正式计时外。任何状态判定失败均停止，不能得到完成回执。

每核记录保存在 cpu-N.jsonl，字段顺序由 receipt.json 标明。所有核心覆盖完整名单并且摘要未变时才生成该回执。该复测提供额外的诊断，原始 514 项性能门槛独立执行。
