# Release workflow / 发布流程

[Notes template / 双语模板](template.md) · [v1.2.0 / 本版说明](v1.2.0.md) · [v1.1.0](v1.1.0.md) · [v1.0.0 example / 首版示例](v1.0.0.md) · [Repository layout / 工作目录](../workspaces.md)

Each stable release binds one version, one reviewed commit and one set of verified files. The branch and annotated tag identify the same commit on publication day. GitHub's **Latest** designation provides stable download links. Never move an existing version tag or replace an already published binary in place.

每一版固定一个版本号、一个审核过的提交和一组验收文件。发布时 `main`、`release/vX.Y.Z` 和 `vX.Y.Z` 指向同一提交。之后 `main` 可以继续开发，版本标签保持不变。最新版本由 GitHub 的 **Latest** 标记管理，不维护浮动 `latest` 标签。

Use the bare version number as the GitHub Release title, for example `1.0.0`. Keep the `v` prefix on the Git tag (`v1.0.0`). Put both languages in the body.

GitHub Release 标题统一使用纯版本号，例如 `1.0.0`。Git 标签保留前缀，例如 `v1.0.0`。产品介绍和中英文说明写在正文中。

The worked commands below describe v1.0.0. From v1.1.0 onward, the additional Linux x86-64 executable `logicsat-rattle-linux-x86_64` is built and checked separately, included in SHA256SUMS and uploaded alongside the three Rust executables. See [Rattle](../../rattle/README.md) for the build command.

下方命令保留 v1.0.0 的示例。从 v1.1.0 起额外构建并独立验收 Linux x86-64 的 `logicsat-rattle-linux-x86_64`。校验清单包含四个程序，发布时连同清单共上传五个文件。构建方法见 [Rattle](../../rattle/README.md)。

## 1. Prepare / 确定版本与范围

- Update the two Cargo packages and their lockfiles. Keep unrelated dependency upgrades separate. Copy [template.md](template.md) to `docs/release/vX.Y.Z.md`. Set `{{VERSION}}` to the numeric version, `{{TAG}}` to the same version prefixed with `v`, and fill in the release-specific text. Remove every placeholder. Use the same supported targets, limits, tests and breaking changes in each language.
- 更新 `rust/Cargo.toml` 和 `tests/benchmark/Cargo.toml` 的版本，分别检查同目录的 `Cargo.lock`。复制发布模板后，按本次真实结果填写中英文变化、兼容性、验证范围和限制。更新中文 `README.md`、英文 `README-EN.md` 和 `CITATION.cff` 中的版本、链接及引用信息。两种语言使用同一份英文图表，新宣传片须单独审片，批准公开链接后再更新 README 预留位置。宣传片、配音、字幕和工程文件均不作为 Release 附件。
- Check identity, remote, default branch and existing names first. A name collision requires an explicit recovery decision. Have the owner review the exact bilingual copy and the four named assets. Keep the promotional video private until separately reviewed. Never attach it to a Release.
- 先确认登录账号、远端仓库和主分支基线。版本分支、标签或 Release 已存在时检查其状态。禁止直接覆盖。发布前须由维护者审核双语正文、附件清单及目标提交。仓库以外部人员可见的内容为准审核，尤其检查本机路径、密钥、第三方数据和原始日志。

Use Bash from the repository root. Set the version and a private artifact directory for the current run. / 以下命令从仓库根目录运行，每次先确定版本与私有产物目录。

```bash
set -euo pipefail
version=1.0.0
repo=Eriemon/LogicSAT
tag="v$version"
branch="release/$tag"
notes="docs/release/$tag.md"
assets_dir="$PWD/results/releases/$tag"
assets=(logicsat-linux-x86_64-musl logicsat-linux-x86_64-gnu logicsat-windows-x86_64.exe)
gh auth status
gh repo view "$repo" --json nameWithOwner,defaultBranchRef,visibility,viewerPermission
git remote -v
git status --short --branch
git ls-remote origin refs/heads/main "refs/heads/$branch" "refs/tags/$tag"
gh release list --repo "$repo"
```

## 2. Build / 隔离构建

Build and test on the designated Linux build host from the reviewed repository files. Record the compiler, target libraries, linker, flags and source identity. If building before the final commit, compare the compiled input files with the committed Git blobs. Rebuild when code, lockfiles or build settings change.

在指定 Linux 构建机的隔离目录中准备准确的源码、测试和锁文件。仅使用经过确认的工具链和依赖源。已有完整缓存时附加 `--offline`。保留构建目录和原始回执，不将工具链、私有设计或整套工作区打包。构建后核对源码与最终提交。示例假定三套 Rust 目标库、Linux 链接器及 MinGW-w64 已配置，Windows GNU 链接器可通过 Cargo 目标配置指定。

```bash
mkdir -p "$assets_dir"
export CARGO_PROFILE_RELEASE_STRIP=symbols
cargo test --release --locked --manifest-path rust/Cargo.toml
cargo build --release --locked --manifest-path tests/benchmark/Cargo.toml
for target in x86_64-unknown-linux-musl x86_64-unknown-linux-gnu x86_64-pc-windows-gnu
do
  flags="-Ctarget-feature=+crt-static --remap-path-prefix=$PWD=/src"
  if [ "$target" = x86_64-pc-windows-gnu ]
  then
    flags="$flags -Clink-arg=-static -Clink-arg=-Wl,--stack,16777216 -Clink-arg=-Wl,--no-insert-timestamp"
  fi
  RUSTFLAGS="$flags" cargo build --release --locked --target "$target" --manifest-path rust/Cargo.toml
done
cp rust/target/x86_64-unknown-linux-musl/release/logicsat "$assets_dir/${assets[0]}"
cp rust/target/x86_64-unknown-linux-gnu/release/logicsat "$assets_dir/${assets[1]}"
cp rust/target/x86_64-pc-windows-gnu/release/logicsat.exe "$assets_dir/${assets[2]}"
```

## 3. Verify / 发布前验收

| Gate / 检查 | Acceptance / 判据 |
| --- | --- |
| Identity / 身份 | Compare each asset with its build output. 每个文件必须与对应构建原件逐字节一致，`--version` 与本次版本相符。 |
| Portability / 平台 | Check the ELF interpreter, shared libraries and PE imports. 两个 Linux 文件均无 INTERP 与 NEEDED，Windows 只依赖系统组件。记录 glibc 名称服务等限制。 |
| Tests / 回归 | Run unit and integration tests for each target with matching build flags. 每个目标使用同一组编译参数执行测试，Windows 交叉编译时记录 Wine 或原生系统及未完成项。 |
| Positive and negative / 正反例 | Run the [FIFO examples](../tests/complex_rtl/README.md) on each packaged executable. 正确候选须归纳通过，故障候选在第 6 帧报告 `full,level` 且退出 1。五帧有界结论不算无界证明。核对 VCD 和 WaveJSON。 |
| Benchmarks / 基准 | Compare by case ID and conditions when the authorized corpus is available. 有数据时逐项核对结论、故障注入和未决集合。未执行的检查明确标记，不能沿用旧版结果充当本版验收。 |
| Integrity / 完整性 | Hash the final files after stripping and before upload. 校验清单仅含三份文件和对应的 SHA-256，文件名使用下表命令中的固定拼写。 |

```bash
(
  cd "$assets_dir"
  sha256sum "${assets[@]}" > SHA256SUMS
  sha256sum -c SHA256SUMS
)
test -s "$notes"
if grep -nE '[{][{][A-Z0-9_]+[}][}]' "$notes"
then
  exit 1
fi
git diff --cached --stat
git diff --cached --check
```

## 4. Commit and publish / 提交与发布

Stage reviewed paths explicitly. Exclude private datasets, machine settings, historical experiment notes, logs and build outputs. Use a fresh branch and an annotated version tag. Review the dry run before the real push. Use the approved title. The example assumes `main` is checked out and the release version is unused.

显式选择已审核的文件，确认暂存内容后提交。以下示例假定当前处于 `main`，且新版本分支与标签均不存在。若源码分支已独立发布，先比对远端提交，只补推已确认缺少的标签。推送前检查远端是否更新，不强推。

```bash
test "$(git branch --show-current)" = main
git commit -m "Release LogicSAT $tag"
commit=$(git rev-parse HEAD)
test -z "$(git status --porcelain)"
git branch "$branch" "$commit"
git tag -a "$tag" "$commit" -m "LogicSAT $tag"
git push --dry-run --atomic origin main "$branch" "refs/tags/$tag"
git push --atomic -u origin main "$branch" "refs/tags/$tag"
git ls-remote origin refs/heads/main "refs/heads/$branch" "refs/tags/$tag^{}"
```

Create a draft with the bilingual notes. Attach only the three executables and the checksum file. Check the draft before making it public. / 先建草稿，使用仓库中的双语原文，核对标题、文件名、大小、摘要和目标提交。明确选择附件，不上传目录或压缩包。

```bash
gh release create "$tag" --repo "$repo" --verify-tag --target "$commit" \
  --title "$version" --notes-file "$notes" --draft
gh release upload "$tag" --repo "$repo" \
  "$assets_dir/${assets[0]}" "$assets_dir/${assets[1]}" \
  "$assets_dir/${assets[2]}" "$assets_dir/SHA256SUMS"
gh release view "$tag" --repo "$repo" --json name,tagName,targetCommitish,isDraft,assets,body
```

Check the GitHub asset digests against the approved originals, including the checksum file. If digests are unavailable, download the draft assets into a fresh private directory and compare the files. / 摘要或文件不一致时保留草稿，暂停发布。检查通过后再将正式版本标为 Latest。

```bash
gh release edit "$tag" --repo "$repo" --draft=false --latest
gh release view "$tag" --repo "$repo" --json name,tagName,url,targetCommitish,isDraft,isPrerelease,assets
gh api "repos/$repo/releases/latest" --jq '{title: .name, tag: .tag_name}'
git status --short --branch
```

## 5. Record and recover / 复核与异常处理

- Confirm the release URL, version, both branches, peeled tag, rendered notes, exact asset list and download checksums. Archive the measurements separately. 验证最新版入口和版本固定链接，向用户提供 Release、提交、分支及测试范围。保存每份附件的最终摘要。
- If an operation times out, inspect remote refs, draft state and uploaded files before retrying. Resume only the missing step. 请求超时后先确认实际状态。若发现同名但内容不同的标签、草稿或文件，停止并确认恢复方案。
- Correct a published build with a new patch version, new notes and fresh checksums. 已公开的代码问题用后续提交修正。已发布程序需要更换时使用新补丁版本，保留旧版本以便追溯。
