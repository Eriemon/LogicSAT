# 非空 RUP 重载和连续查询

[Lean 源码](../../../tests/lean/test_reload.lean)在 `results/solver-verification/repair/rewind/verified` 中导入 `test_restart`。运行 `lean -j2 -DwarningAsError=true --root=../tests/lean -o test_reload.olean ../tests/lean/test_reload.lean`。`reload.log` 记录十条定理及模块摘要。该模块针对可翻译的 `rewind` 候选。当前默认实现仍用迭代器、标准排序与去重，不能将这个候选的证明移植为默认实现的结论。

`result_value` 从 Aeneas 的全正确性规格取出成功结果，仅用于已证明安全的操作。`loadRows` 将各次真实 `Checker.insert` 放在原有的 `Result` 运算中。`load_suffix` 对剩余行数归纳，用一轮真实循环的展开等式证明任意起始下标与剩余行的顺序处理对应。它不假设插入成功。`loaded` 取起点零，`batches` 证明分段与整批的结果相等，失败和不终止都随原运算传播。

`reset_load` 用相同的空载重置替换非空重启的初始化部分，保留每一行及原有顺序。`replay` 一次执行真实 `implies`，只在肯定时插入。`check_rows` 证明这和逐次调用 `step` 完全一致。`session` 在两倍变量数加二能放入机器字时，给出初始化的全部清洁条件和从重载到多次查询的结果等式。空切片用于构造同一初始化，实际加载的公式没有非空或空行限制。

`legal` 检查非零文字和变量界。`closed_scan` 展开已关闭状态下的实际输入扫描，按剩余字数归纳，覆盖零文字、越界、空行和合法行。`closed_step` 和 `closed_queries` 证明已关闭时每个返回值恰好等于全行合法性，状态保持不变。未闭合的是一般状态下插入、传播与冲突相对于 RUP 逻辑蕴含的证明。
