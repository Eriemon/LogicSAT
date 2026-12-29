# 外部 RTL 与随机变形留出集

所有旧原件、修复版、公开样例和用于调优的衍生测试都视为开发数据。这里将锁内五个 GitHub 仓库作为完整的外部来源组，同一参考及其所有变体只在同一组中出现。未用 LogicSAT 的表现筛选。首次查看成绩后，该批作为回归数据，不再当作未见样本。用新的独立仓库才能再次衡量跨来源泛化，换随机种子只提供新的变形。

从项目根目录用 `python3 -B tests/benchmark/test_holdout.py download SOURCES` 通过 GitHub CLI 逐个读取锁定的公开 blob，也可使用事先核对的同一份 SOURCES。download 不运行仓库脚本。build 和 verify 离线运行，需要 Yosys、Icarus、vvp。所有输出以独占方式新建。

```sh
python3 -B tests/benchmark/test_holdout.py build SOURCES --rust RUST --rattle RATTLE --bundle PACK
python3 -B tests/benchmark/test_holdout.py verify SOURCES --rust RUST --rattle RATTLE --bundle PACK --seal DIGEST --output OUT
```

build 在生成种子前绑定两份二进制。signature 对旧库与候选进行去注释、统一标识符的近重复检查，不判断功能等价。screen 只对锁定输入运行，拒绝时序逻辑、外部包含、非预期系统任务和未定义输出。Yosys 解析并展平，提取 AND、NOT 与端口连接，拒绝未知单元或多重驱动。所有排除记录均保留。不要用未经审查的来源替换锁。

variants 从实际逻辑网络生成匿名且顺序随机的等价实现。包括内部名称和独立门顺序变换、交换操作数、德摩根变换、插入双反相、输出位反相、稀疏触发反例、内部节点取反及左右交换。原始源文件和网表转换的直接对比另计。oracle 对每对都用 Yosys SAT 求标签。内部修改可能被逻辑掩蔽，按独立求解实际结果计分。对其他变换还要求符合构造语义。derive 保留失败原因，禁止超时充作标签。

PACK 是私有自包含 JSON，保存提交、来源路径、许可证原文、全部源文件、变体源码、独立标签与筛查记录。原始输入对的 left 为 null，表示从同一个 JSON 的 sources 读取该条原文。保存程序打印的 DIGEST 于独立回执以固定验收输入。verify 仅需 PACK 与摘要，SOURCES 参数保留用于统一调用。evaluate 在读取时核对摘要、锁和二进制，执行后复查二进制。check 每次只传临时匿名文件和顶层给求解器，两版运行后才用 Icarus 核对每个输出反例。清空外部搜索路径不等于文件系统隔离。不得把此协议称作恶意进程的安全沙箱。未决、超时、错误和重放失败均不通过，不以发布图筛选条件剔除。

derive 对反斜杠开头、以空白结束的方括号数字标识符使用十六进制一一改名，保留映射与原文，拒绝名称冲突。该类标作 escaped，与无改名的 original 分开。oracle 只在自己的临时 Yosys 脚本要求显示 trigger，保证常量反例也留下明确输出。冻结的计时命令不变。
