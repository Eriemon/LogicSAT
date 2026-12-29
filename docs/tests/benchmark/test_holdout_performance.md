# 已封存外部对照的性能复核

`taskset -c 8-15 python3 -B tests/benchmark/test_holdout_performance.py PACK RUST_BASE RUST RATTLE_BASE RATTLE OUT --seal DIGEST`。先运行 test_holdout.py 的独立正确性和反例回放，不能用本程序代替。

main 检查封存摘要、冻结驱动、候选程序身份和完整标签。每个外部输入对只标上顺序号，按 CPU 交错分派。measure_group 生成临时文件并复用 test_acceptance 的 worker，基线和候选各预热一次、计时 31 次，另行核对内部计时开关前后的标准输出。遇到失败则记录原因，保留该输入在总分母中，不给出虚构时间。全部结束后按原顺序写入 measurements.jsonl，任何未计时项均导致非零状态。外部结果与开发集分开，不用于调整算法。
