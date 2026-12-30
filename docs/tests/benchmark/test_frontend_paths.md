# 生成区和前端边界回归

运行 `python3 -B tests/benchmark/test_frontend_paths.py BINARY --seed SEED`。variants 复用 test_generated_reductions.pairs，分别将生成变量的声明移到生成区域、循环头。两种形式各自检查完整结果、翻位和丢弃部分积。单独构造两个循环复用局部名称，并覆盖位宽变化、双字符运算符、UTF-8 注释和初始化线网。

verify 对每个输入独立启动程序，校验退出码和唯一的状态行。发生差异时必须由 Icarus 重放两端并核对输出。main 在临时目录运行全部组合，另对变量底数幂检查原有拒绝行为。历史程序、当前基线和候选均仅支持常量幂，不能将变量底数误标为支持。
