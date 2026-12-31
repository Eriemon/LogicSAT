# RTL 词法边界与解析精化

[Lean 文件](../../../tests/lean/test_rtl_refinement.lean)在 Lean 4.19.0 下检查 14 条定理和四个边界示例，使用与生产文件相同的版本。完整的源语言前端仍有未闭合的实现义务。

## 运算符和记号

`extractLevels` 在展开阶段定位当前源码中的优先级匹配，检查右操作数使用的递归阈值并解析分组、数字和终止分支。`levels%` 把结果变成 Lean 数据。它只支持当前匹配表的写法，读取和解释源码属于信任边界。`rustLevels`、`generalLevels`、`fastLevels` 分别来自 [Rust](../../../rust/src/rtl.rs)、[Rattle 通用](../../../rattle/src/general/rtl.rt)和[快速](../../../rattle/src/rtl.rt)解析器。

`expected` 枚举通用路径的 25 个二元运算符。`shared_table` 对照两套通用表。`fast_table` 对照快速前端额外的条件选择优先级以及其实际支持的二元子集。`nesting` 证明相同的一级偏移不改变右操作数的嵌套判定。单纯证明优先级数值并不能推出整个表达式解析正确。

`Quoted` 将引号正文定义为普通字符和转义字符对。`scanString` 从开引号后开始，遇到未被转义的引号返回其后的精确剩余文本。`string_boundary` 与 `missing_quote` 分别覆盖正常结束和缺少结束引号的情况。`space` 描述 ASCII 空白集合，`escaped_boundary` 证明转义名在首个空白处停止。模型按字符表达，生产实现按字节检查 ASCII 分隔符。UTF-8 与所有非法输入的对应仍需程序层验证。

## 有明确范围的端到端解析

`TermTree` 使用一位输入 a、b，取反、与、异或。`render` 输出二元式完全加括号的字符序列，`depth` 定义递归深度。`readTerm` 消耗一个表达式并返回剩余字符。`parse_render` 对任意足够预算和任意后缀证明渲染后读取能恢复原树和原后缀。`read_consumes` 给出反方向，即读成功必然恰好消耗该树的全部表示。

`header` 和 `ending` 固定模块头和尾部。`moduleText` 拼接完整模块。`parseModule` 要求模块头完全匹配、读取表达式成功且尾部无额外字符。`depth_bound` 证明表达式长度足以作为递归预算。`parse_module` 和 `exact_consumption` 给出完整模块读写的双向等价。错误括号和模块尾部多余字符有负例。

`interpret` 直接解释两输入布尔函数。`lowerTerm` 将语法树降低为上一轮证明的 `Wire`，`interpret_exact` 证明每个输入下真值相等。`compareText` 解析双方，生成异或差异，按两套真实门子句之一构造公式并调用参考搜索。`source_exact` 和 `compare_accepted` 证明在此文法下输出无解当且仅当所有输入的输出相等。解析失败返回空结果，不产生等价结论。

这些模块定理覆盖的是上述精确文法。生产入口还包括宏、模块选择、参数、类型、数组、生成语句、进程和时间语义。对实际 `load_ordered` 的受限内存提取已生成中间表示，但 Aeneas 对跨层跳转、提前返回和生命周期约束仍报错。实际程序通过 [Icarus 逐输入对照与故障检验](../benchmark/test_refinement.md)，该检查与文法定理各自独立。

## 复核

先按[判定链](test_decision_chain.md)编译前置模块。在包含上述三份生产源码的验证根目录设置 `LEAN_PATH="$PWD"`，执行 `lean -j2 -DwarningAsError=true tests/lean/test_rtl_refinement.lean`。检查 `rtl-proof.log` 中 14 条公理报告以及零退出码。
