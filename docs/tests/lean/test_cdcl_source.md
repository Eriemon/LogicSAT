# Rust CDCL 生产函数的 Lean 检查

[验证文件](../../../tests/lean/test_cdcl_source.lean)导入[监视桶索引证明](test_watch_bucket.md)。本次从 [rust/src/sat.rs](../../../rust/src/sat.rs) 直接选择三个新的生产调用点，使用与前次相同的锁定 Cargo 工程、Miri 目标标准库、Charon、Aeneas 和 Lean 4.38.0-rc2。没有手写或替换目标函数的定义。

## 四个结论

**`take_exact`**。设旧跨度起点为 $s$、长度为 $n$、绝对位置为 $p$、物理表为 $D$。前提为 $s\le p<s+n\le |D|$。先推出 $n>0$，再由长度界证明 $s+(n-1)$ 不溢出。对任意可复制的元素类型，函数返回 $D[p]$，跨度起点和容量不变，长度变成 $n-1$，整个新表等于 $D[p\leftarrow D[s+n-1]]$。因此覆盖了末尾删除和中间填洞，也约束了未修改位置。该定理不将非活跃区中的旧尾项当作活跃元素。

**`marker` 与 `mark_exact`**。输入为标记切片、变量、上一个支点和决策层。给定合法下标，若变量是支点、属于零层或已经被标记，返回假并保留原表。否则返回真且只修改该变量的标记。它对应第一次遇到该变量时是否执行计数或收集操作，未涉及浮点活动度的具体数值。

**`keepSpec` 与 `keep_exact`**。直接对比当前已赋文字与请求，必须连同极性匹配。若请求位于已保留层内，不再增加层数。仅允许下一连续层的决策延长前缀。计算 $k+1$ 的分支满足当前层号大于 $k$，故该加法不会溢出，无需额外排除最大的输入层号。

**`Request`、`scan`、`covers` 与 `scan_covers`**。`Request` 提供已映射的请求、当前值、层号及是否由原因蕴含。`scan` 按顺序实际调用提取出的 `sat.keep_level`，失败时立即停止。若从层 $k$ 到 $j$，则 $k\le j\le k+|xs|$，而且每个 $k<i\le j$ 都能在请求中找到同层、值一致且不是蕴含的决策。此项是提取函数的组合证明，仍要从生产的 `Session::ask_before` 证明生成的参数和轨迹一致。

## 检查方法与边界

在[前置环境](test_rup_force.md)中将 `OUT` 指向新的 `refined` 目录，使用独立的 Cargo 目标目录。提取命令保留前一批四个入口和标准库展开选项。

```sh
export CARGO_TARGET_DIR="$OUT/target"
mkdir -p "$OUT"
(
  set -e
  ulimit -c 0
  ulimit -v 8388608
  cd rust
  charon cargo --preset=aeneas --sysroot miri \
    --start-from crate::rup::key --start-from crate::sat::holds \
    --start-from crate::rup::force --start-from crate::sat::bucket \
    --start-from crate::sat::take_watch --start-from crate::sat::mark_cut \
    --start-from crate::sat::keep_level \
    --include 'core::num::_::unsigned_abs' --include 'core::num::_::wrapping_abs' \
    --include 'core::num::_::is_negative' --include 'core::num::_::wrapping_neg' \
    --dest-file "$OUT/logicsat.llbc" -- --target x86_64-unknown-linux-gnu --locked --offline --bin logicsat
  cd "$OUT"
  aeneas -backend lean -dest . logicsat.llbc
)
```

从根目录设 `PROOFS="$PWD/tests/lean"`，把 `OUT` 以及固定版本的 Aeneas 和 mathlib 编译模块加入 `LEAN_PATH`。在 `OUT` 下先编译 `Logicsat.lean`，再按 `test_rup_force`、`test_watch_bucket`、`test_cdcl_source` 顺序用 `lean -j2 -DwarningAsError=true --root="$PROOFS" -o "$name.olean" "$PROOFS/$name.lean"` 检查。之前的对象不能替代当前提取结果。

本轮 `results/solver-verification/repair/rust-proof/refined/` 保留生成模块和三份日志，分别有 4、7、4 条定理通过。生成模块中有 11 个定义，未引入新的未实现声明。公理依赖限于 `propext`、`Quot.sound` 和 `Classical.choice`。

首轮尝试整段翻译 `WatchLists::relocate` 时，范围谓词和向量区间复制留下未实现的外部声明。`Search::resolve` 在活动度浮点更新处被拒绝。`Search::propagate` 和 `Session::ask_before` 仍遇到跨循环控制流及线程局部变量接口问题。未把这些未闭合的模块接入通过的证明。扩容及完整冲突分析的数学结论见[状态模型](test_cdcl_refinement.md)。

后续的 [test_translation](test_translation.md) 已消除区间复制和范围谓词的翻译障碍，直接证明了生成方法的扩容、原地追加及搬移后状态。浮点事件的逻辑部分与反向支点扫描也已分开检查。
