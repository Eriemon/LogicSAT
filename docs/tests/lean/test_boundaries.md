# 浮点更新与 RTL 字节边界

[Lean 脚本](../../../tests/lean/test_boundaries.lean)使用 `symmetric/verified` 中的 `test_binary64`、`test_search_chain` 和 `test_translation`。在该目录执行 `lean -j2 -DwarningAsError=true --root=../tests/lean -o test_boundaries.olean ../tests/lean/test_boundaries.lean`。七条定理的检查记录位于 `boundaries.log`。

`product` 和 `sum` 把整数尾数、指数、舍入与特殊值模型重新打包成 Lean 浮点值。`mul_value` 和 `add_value` 给出数值对象本身的等式，允许把上一操作的结果继续用于下一次比较或运算。`machine_scores` 对任意分数数组、增量、增长因子、阈值和缩放因子，把 Aeneas 提取的泛型 `sat.next_bump` 实例化成 Lean `Float` 操作。分支判断使用增长后已舍入的值，触发时对每个旧分数及增量分别重标度。`score_step` 连接加分、增长、阈值和二次舍入后的位表示。比较使用 Lean `Float.lt`，常量按已解析的二进制值传入。这里没有把硬件指令、浮点环境、编译器或 NaN 载荷处理当作公理。直接翻译实际 f64 操作仍出现占位，该失败模块不在导入链中。

`protected_progress` 在原来的 `tokenResult` 上同时给出成功结果严格为正且不超出剩余输入。`operator_progress` 对非空字节串给出相同进度和最长匹配宽度。`comment_progress` 把两个已经消费的注释前缀字节计入范围，证明块注释成功时还至少消费两个字节，行注释允许文件末尾的空正文。保留原有的未闭合错误分支。字节索引范围不等同于 UTF-8 分界合法，也没有证明宏展开、完整语法树到网表和时序语义。
