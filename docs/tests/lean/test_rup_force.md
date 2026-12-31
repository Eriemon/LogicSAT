# Rust 文字编码、求值与反向单位传播赋值的实现验证

[验证文件](../../../tests/lean/test_rup_force.lean)对应 [rust/src/rup.rs](../../../rust/src/rup.rs) 的 `key`、`force` 及 [rust/src/sat.rs](../../../rust/src/sat.rs#L16) 的 `holds`。验证的输入是从完整 Cargo 包选择该函数生成的 Lean 模块 `Logicsat`。源文件需与本轮锁定版本匹配。生成器输出只作构建输入，禁止用手写函数替换。

## 语义

`magnitude` 在 32 位有符号字上对负数做回绕取负，再重解释为无符号字，从而覆盖最小负数。`unsigned_abs_correct` 将从标准库展开的四个辅助函数化为该操作。`key_correct` 按 32 位字给出左移一位并并入符号标志的结果。该恒等式不代表在超出产品有效变量范围时仍可无损编码。`holds_correct` 在下标有效时，将模型检查还原为对应位是否等于文字的正极性。

`assigned` 以相邻槽表示同一变量的正反文字。`trail` 按首次赋值顺序记录被强制为真的文字，稍后可按顺序撤销。令 `l` 为已经编码的 32 位无符号文字。`index` 使用与生成器相同的目标字长转换。`opposite` 先翻转最低位，再转换为下标。

`outcome` 描述三个互斥分支的返回值和完整后状态。优先级和源码一致。

| 进入条件 | 返回标记 | 赋值表 | 轨迹 |
| --- | --- | --- | --- |
| 反文字已真 | 假，发现冲突 | 原表 | 原轨迹 |
| 反文字未真且本文字已真 | 真 | 原表 | 原轨迹 |
| 两者都未真 | 真 | 只将本文字位置设真 | 恰好在末尾追加一次本文字 |

`force_correct` 对两个索引均在界内、轨迹可再放一个元素的任意输入状态陈述该后置条件。采用 Aeneas 的 `spec_bind` 分解单次索引读取，再由条件分支使用 `Slice.update_spec` 和 `Vec.push_spec`。没有假定输入轨迹已去重。函数只保证本次遇到已置位的文字时不重复追加，不能修复传入的非法轨迹。

## 源码和翻译边界

| 输入 | 标识 |
| --- | --- |
| Rust 源文件 `rust/src/rup.rs` | `e407c8043e440d1e412eeb76d3b7dae387a6247a9df39276c1f0b0c3eb716a8c` |
| Charon | `0.1.343`，提交 `bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9` |
| Aeneas | `nightly-2026.12.30-f06cd91` |
| Rust | `nightly-2026-11-25` |
| Lean 与配套 mathlib | `v4.38.0-rc2` |
| 实际生成的 `keys/Logicsat.lean` | `298b86fbc144ee3148cc2f62b07b50795791007133db40bfa229adc96dd6dd57` |

依照 [Aeneas 上游的版本配对说明](https://github.com/AeneasVerif/aeneas/tree/f06cd91)与 [Charon 的命令说明](https://github.com/AeneasVerif/charon/tree/bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9)配置独立工具目录。本次未改系统默认工具链。应保持原始 Cargo 输入及锁文件不变，项目中各次验证只传入指定的函数路径。禁止用某个输入样例替代源码。

在已经配置对应工具和离线依赖的项目根目录，使用以下提取步骤。`OUT` 是独立生成目录，`RUSTUP_TOOLCHAIN` 选择与 Charon 相同的 nightly。

```bash
export OUT="$PWD/results/solver-verification/repair/rust-proof/keys"
export RUSTUP_TOOLCHAIN=nightly-2026-11-25
mkdir -p "$OUT"
(
  set -e
  export CARGO_TARGET_DIR="$OUT/target"
  ulimit -c 0
  ulimit -v 8388608
  cd rust
  charon cargo --preset=aeneas --sysroot miri \
    --start-from crate::rup::key --start-from crate::sat::holds \
    --start-from crate::rup::force \
    --include 'core::num::_::unsigned_abs' --include 'core::num::_::wrapping_abs' \
    --include 'core::num::_::is_negative' --include 'core::num::_::wrapping_neg' \
    --dest-file "$OUT/logicsat.llbc" -- --target x86_64-unknown-linux-gnu --locked --offline --bin logicsat
  cd "$OUT"
  aeneas -backend lean -dest . logicsat.llbc
)
```

验证的边界包括 Charon 对 MIR 的提取、Aeneas 的翻译以及所用标准库模型。三个函数均取自完整工程。调用方的文字范围校验、队列撤销、监视列表移动、单位传播迭代和证书文本解析仍是独立义务。首次只用普通标准库时，`unsigned_abs` 成为未定义的外部公理。改用 Miri 的标准库 MIR，按 Charon 的模式语法明确包含四个调用，重新生成的模块包含七个定义，没有额外的 `axiom`、`opaque` 或 `sorry` 声明。本地验证目录 `results/solver-verification/repair/rust-proof/keys/` 保存最终的生成源码。较早的 `force/` 是仅提取一个函数的诊断记录。

## Lean 检查

本轮在 server_6 隔离目录中提取并编译，两个编译步骤均以警告为错误。重复检查须设置 `LEAN_PATH`，使其包含与固定版本匹配的 Aeneas 后端、mathlib 及相关依赖的已编译模块，并使用与后端相同的 Lean 版本。首次构建还要安装固定 nightly 对应的 Miri 和 Rust 源码，执行 `charon print-sysroot --sysroot miri`，确认返回的是 Miri 构建的目标标准库。主机依赖与目标依赖不能混用其他验证模式的 Cargo 缓存。

```bash
PROOFS="$PWD/tests/lean"
(
  set -e
  cd "$OUT"
  export LEAN_PATH="$OUT:$LEAN_PATH"
  lean -j2 -DwarningAsError=true -o Logicsat.olean Logicsat.lean
  lean -j2 -DwarningAsError=true --root="$PROOFS" -o test_rup_force.olean "$PROOFS/test_rup_force.lean"
)
```

`keys/strict.log` 的退出码为 0。四条定理的公理依赖仅有 `propext`、`Classical.choice` 和 `Quot.sound`。其中 `unsigned_abs_correct` 针对从标准库提取的操作链，其余三条对应 LogicSAT 的函数。成功表示 Aeneas 生成的这些定义在给出的输入前提下符合规范。它不证明 Rust 编译器、Charon 和 Aeneas 本身的正确性，也不覆盖整个 RUP 检查器。

负例仅在隔离副本将 `trail.push(l)` 替换为 `trail.push(l ^ 1)`。从该 Rust 副本重新生成的模块使同一份 `force_correct` 无法闭合，其他三条仍可闭合。原件与负例的摘要和检查记录保存在 `verified-rust.log`。
