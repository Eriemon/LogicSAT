# 声明规模和作用域验证

从项目根目录运行 `taskset -c 7 python3 -B tests/benchmark/test_signal_scope.py RUST_BASE RUST RATTLE_BASE RATTLE OUT`，限定一个 CPU，输出到新目录。main 记录四个程序的摘要，前后检查冻结输入一致性。所有调用使用 test_acceptance.worker，包含一次预热和 31 次正式调用。输出为 binaries.json 与按顺序编号的 case 文件，id 表示生成的取反级数。

chain 用连续的单比特反相和独立线网声明构造组合电路。16、64、256、1024、4096 级的期望均为原输入，可直接由偶数次取反推出。最后一项先建立 128 个信号，再在三个生成块内使用同一个局部名称，退出后在外层重新声明该名称并取反接到输出，要求获得反例。该项用于发现局部名称残留。例子不取自外部留出集，测量包括进程开销和求解的全部时间。
