# 本地与远端工作目录

本地和远端各自维护一份 Git 工作区，通过 [LogicSAT](https://github.com/Eriemon/LogicSAT) 的 `main` 分支交换已审查的改动。两端的 `origin` 均指向 `https://github.com/Eriemon/LogicSAT.git`。提交和推送在本地完成，远端按需拉取，未提交的文件不会自动同步。

## 文件放在哪里

| 相对路径 | 用途 | 是否随 Git 同步 |
| --- | --- | --- |
| `README.md`、`LICENSE`、`docs/` | 项目说明、许可证、功能规划和工作流程 | 是 |
| `.gitattributes`、`.gitignore` | 统一文本换行，排除私有配置和生成物 | 是 |
| `.settings/` | 本地项目绑定、远端工作区状态和连接工具的运行记录 | 否 |
| `ref/` | 各机器上的私有 RTL 或参考输入 | 否 |
| `results/` | 各机器生成的日志、轨迹和报告 | 否 |
| `target/`、`bazel-*`、`dist/` | 构建和分发产物 | 否 |

目录按需创建。开发开始后，计划用 `rust/` 和 `rattle/` 分别存放两套实现，用 `tests/` 存放可公开的共用用例。

## 同步一次改动

1. 在本地用 `git status --short --branch` 和 `git remote -v` 核对分支与目标。逐个暂存准备公开的文件，用 `git diff --cached` 检查实际内容，特别留意私有设计、凭据和机器路径。
2. 提交后用 `git push origin main` 发布。用 `git rev-parse HEAD` 记下完整提交号。
3. 在远端工作目录确认当前分支为 `main`，且 `git status --porcelain` 没有输出。执行 `git fetch origin main`，再检查 `git rev-parse origin/main` 是否为上一步的提交号。
4. 提交号相符时执行 `git merge --ff-only origin/main`。再次核对 `git rev-parse HEAD` 和工作区状态。两端提交号一致只说明受 Git 管理的内容一致，私有输入和工具版本需要单独核对。

远端已有改动、提交号不符或无法快进时，先保留现场，用 `git status` 和 `git log --oneline --left-right HEAD...origin/main` 排查差异。网络中断时先确认拉取是否完成。不要用整目录覆盖来处理分歧。

## 检查私有文件

在任一工作区执行 `git check-ignore -v .settings/project.local.json .settings/project.remote.json ref/design.v results/trace.vcd`，可查看这些路径命中的忽略规则。用 `git ls-files -- .settings ref results` 检查是否已有跟踪项。忽略规则对已跟踪的文件无效。
