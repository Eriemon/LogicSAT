# tests/rattle/test_performance.py

从仓库根目录启动，在同一逻辑 CPU 上交替比较优化前 Rattle、优化后 Rattle、Rust。三个位置参数都是可执行文件。测试机上使用以下命令。

```sh
taskset -c 7 python3 -B tests/rattle/test_performance.py \
  results/rattle/baseline-d501ac5 results/rattle/targeted/candidate \
  results/source_release/bin/logicsat-linux-x86_64-musl
```

`main` 校验进程只绑定一个 CPU，解析三个程序的绝对路径，记录程序和私有清单摘要。清单必须提供 506 个不同的组合 equiv 任务，另外读取 15 份 CNF。复用 [公开回归](test_equivalence.md) 的顶层和首次差异表，构造正确与故障共 16 项。时序正例使用归纳，反例做十帧有限检查。在两种计时模式中使用相同参数和输入。每项按三版的全部六种次序轮换，先各预热一次，私有 RTL 计六轮，公开 RTL 和 CNF 各计十二轮。

`sample` 在数据集工作目录启动新进程并捕获全部输出。`legacy` 沿用原来的 Python 超时参数，包含等待轮询。`blocking` 使用阻塞等待，通过 Linux 的 SIGALRM 在 15 秒时调用 `expired` 抛出异常，退出等待时解除闹钟。两种模式都保留相同外层期限。测量从启动子进程前到返回完整输出为止。

`compare` 要求状态行唯一且与标签一致，允许归纳状态携带关系描述，反例必须返回 1。CNF 必须返回 UNSAT，使用 [test_sat.verify](test_sat.md) 交叉验证每份证书，两版 Rattle 的证明均交给 Rust，Rust 的证明交给新 Rattle。复核时间不计入求解。失败或超时终止运行，只有完整执行才写 `results/rattle/targeted/timings.json`。每个任务保留三版原始毫秒采样和各自中位数。历史测量目录 tuning 保留不动。

原有 343 项按首轮本地归档 `results/rattle/benchmark-rattle.json` 的 paired ID 集合选取。该分组仅用于汇总，不作为求解器输入。其余 163 项采用集合差，分组前检查 ID 唯一、总数和包含关系。

## 独立结果目录

`main(target)` 允许 Python 调用者传入结果目录，以便保留历史三版计时。直接执行脚本仍默认写入结果树中的 targeted 目录。测试命令、样本数、预热、计时、超时和交叉复核规则完全相同。本轮在项目根目录调用，传入 Path("results/rattle/acceleration")。

## 单文件输入

sample、compare 和 main 共享 [inputs](../benchmark/test_dataset_json.md) 的临时输入目录。首次解码与生成文件在测时前完成，内部保留相对参数。公开测试的两份 RTL 使用绝对路径，不再假定工作目录上级就是项目根。原 343 分组的历史编号需按迁移时的清单顺序转成当前 LS 编号。
