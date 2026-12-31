# 二进制浮点活动度边界测试

[测试脚本](../../../tests/benchmark/test_activity.py)从 `rust/src/sat.rs` 读取 `Activity`、`impl Activity for f64` 和 `next_bump` 的同一段源码，在隔离结果目录生成独立 Rust 程序。用 `rustc --edition=2021 -O` 编译，不改求解器和系统工具链。入口为 `python3 -B tests/benchmark/test_activity.py floating`，输出目录须为新目录。`summary.json` 记录原源段摘要，`observations.txt` 保存所有输入与返回位型。默认执行 Rust，增加 `--rattle` 和工具链根路径后执行 Rattle。

`rattle_probe` 从 `rattle/src/general/sat.rt` 的实际加分、增长、阈值和重标度语句生成独立诊断程序。只替换被测数组和变量的绑定，按原执行顺序输出与 Rust 相同的八个字段。使用隔离目录已有的 Rattle 编译器和 core、std 等库，以 `--unproved -O3 --whole-program` 构建诊断程序，不能将这个程序当作正式 Rattle 程序定理。两次执行的结果分别在 `safety/rust-bits` 和 `safety/rattle-bits`。两个 `observations.txt` 字节完全相同。[binary64 证明](../lean/test_binary64.md)另给出 Lean 模型全输入域结论。

`vectors` 覆盖两个符号、2048 个指数编码和七种尾数边界，每个输入配同值、反符号和相隔约 53 位的值，再在实际阈值附近加入 30 对。`encode` 将以最小次正规数为单位的有理数通过最近偶数舍入打包，保留零符号并处理正负溢出。`addition` 以整数实现带符号加法并独立处理反向无穷、符号零和相消。`multiply` 对增长和缩放的精确二进制常数应用同一规则。

`expected` 预测六个观测量，包括两次乘法、加法、阈值比较、下一增量和槽重标度。`verify` 严格核对输入顺序、行数和每个观测。对普通值、无穷、零及未触及槽比较完整位型。算术产生的 NaN 必须是静默 NaN，记录原始载荷，不要求跨硬件保留载荷或符号。此规则只属于新增异常值实验。生产轨迹检查仍拒绝非有限分数。有限样本不能证明所有 IEEE 754 指令和所有位型的等价性。
