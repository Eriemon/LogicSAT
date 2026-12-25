# rattle/MODULE.bazel

以 `rattle/` 为独立的 Bazel 模块根目录，声明上游 `rattle` 依赖，编译 FST 时还需要同一目录下的 `examples/zlib` 源文件。模块不记录本机路径。若环境中有完整的 Bazel 和上游源码，切换到该目录并使用 `bazel build --override_module=rattle="$T" //:logicsat`，其中 `T` 指向含上游 `MODULE.bazel` 的绝对目录。缺失上游或证明未闭合时不能视作通过。实测使用同一上游的直接编译器，见 [BUILD 说明](BUILD.md)。
