# RUP 公式替换和临时赋值清理

[Lean 文件](../../../tests/lean/test_restart.lean)对应 `implication/candidate.patch` 中的 `rust/src/rup.rs` 和 `rust/src/sat.rs`。在 `results/solver-verification/repair/implication/verified` 配置 Lean 4.38.0-rc2 和既有 Aeneas 依赖，先编译 `Logicsat.lean`、`test_rup_force`、`test_watch_bucket`、`test_cdcl_source` 及 `test_translation`。运行 `lean -j2 -DwarningAsError=true --root=../tests/lean -o test_restart.olean ../tests/lean/test_restart.lean`。该候选的 `restart.log` 记录九条定理。`rewind` 候选也通过相同模块。不能将这组结果直接归到未改的正式实现。

## 翻译限制及改造

原实现的 `Vec.clear`、`reserve`、切片排序、去重、窗口迭代和切片模式解构会引入未实现声明或借用投影错误。候选的 `clear_rows` 与 `clear_buckets` 通过零长度 `resize` 清除有效内容，偏移表重置为单个 0，桶重新填入默认空跨度。`sift`、`sort_keys` 以堆排序保留无符号键序，`compact_keys` 原地压缩重复项并检测相邻互补键。排序不使用比较闭包或额外行缓冲。`insert` 按长度处理空、单元、二元或长行。`implies` 使用显式游标检查文字边界、加入反向假设并逐个清除整个临时后缀。`step` 仅在蕴含检查成功之后写入。相同的测试探针在诊断构建中额外对照标准库排序、去重及互补检测。

## 逻辑结论

`zero` 用 Aeneas 自带的 `Vec.resize_spec` 证明长度清零的结果。`clear_rows`、`clear_buckets` 比较两份旧容器的重置结果。`forget` 对任意两份旧检查器、变量数和替换行集，证明生产 `restart` 产生相同的 `Result`，不要求旧检查器合法或未冲突。`queries` 连续调用实际提取的 `step`，`session_independent` 将相等性延伸到重启后任意有限的检查序列。它包括失败结果的相等，不单独保证成功或判定正确。

`clean` 列出赋值表、两类桶、子句偏移、临时缓冲和游标的完整空状态。`no_rows` 和 `buckets` 分别处理空装载循环和任意桶数的重建，`empty_restart` 在 $2n+2$ 不溢出的条件下证明切换到空公式确实成功并满足 `clean`。`cleanup` 证明 `implies` 清理循环等同于依次把后缀每个键对应的值清零，并保留清理入口时的其他结构。这里未假定传播之前和之后监视次序相同。

非空装载、堆排序和传播的全部逻辑正确性仍需分别建立。诊断副本在每次真实重启时将有效状态与同公式的新建实例比较，覆盖缓存重用和长行迁移。它不能替代对所有输入的等价证明。
