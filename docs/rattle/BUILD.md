# rattle/BUILD.bazel

`logicsat` 是 Rattle 的二进制目标，默认入口为 `src/main.rt`，入口引用快速路径的 logic、rtl、sat 和通用查询模块 general，后者按目录加载各子模块。直接依赖是 Rattle 标准库与同一上游树中的 inflate。后者用于 FST 压缩数据。启用 const_eval 以解析来自依赖的常量布局。开启 O3 和整程序优化以便对传播和逐位逻辑内联。构建规则保留默认的证明要求，未声明公理或免证模块。

在 [MODULE 配置](MODULE.md) 所述的工具环境中执行。当前验收使用 [直接编译](../../rattle/README.md) 和运行测试，未取得 Bazel 构建或 AnTT 证明结果，不能把该目标的声明当作证明。
