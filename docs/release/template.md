[简体中文](#简体中文) · [English](#english) · [示例 / Examples](https://github.com/Eriemon/LogicSAT/tree/{{TAG}}/tests/complex_rtl)

## 简体中文

{{ONE_SENTENCE_USER_OUTCOME_ZH}}

### 主要变化
- {{CHANGE_ZH}}
- {{COMPATIBILITY_OR_UPGRADE_ZH}}

### 下载与校验
Linux x86-64 可选 [musl 静态版](https://github.com/Eriemon/LogicSAT/releases/download/{{TAG}}/logicsat-linux-x86_64-musl)或 [glibc 静态版](https://github.com/Eriemon/LogicSAT/releases/download/{{TAG}}/logicsat-linux-x86_64-gnu)。[Windows x64](https://github.com/Eriemon/LogicSAT/releases/download/{{TAG}}/logicsat-windows-x86_64.exe) {{WINDOWS_VALIDATION_ZH}}。

请用同一版本的 [SHA256SUMS](https://github.com/Eriemon/LogicSAT/releases/download/{{TAG}}/SHA256SUMS) 核对文件。Linux 下载后加上可执行权限。`--version` 应显示 `LogicSAT {{VERSION}} native Rust`。

### 验证与限制
{{TEST_COUNTS_PLATFORMS_AND_LIMITS_ZH}}

## English

{{ONE_SENTENCE_USER_OUTCOME_EN}}

### Changes
- {{CHANGE_EN}}
- {{COMPATIBILITY_OR_UPGRADE_EN}}

### Downloads
| Platform | File | Notes |
| --- | --- | --- |
| Linux x86-64 | [logicsat-linux-x86_64-musl](https://github.com/Eriemon/LogicSAT/releases/download/{{TAG}}/logicsat-linux-x86_64-musl) | Static musl, portable Linux build |
| Linux x86-64 | [logicsat-linux-x86_64-gnu](https://github.com/Eriemon/LogicSAT/releases/download/{{TAG}}/logicsat-linux-x86_64-gnu) | Static glibc |
| Windows x64 | [logicsat-windows-x86_64.exe](https://github.com/Eriemon/LogicSAT/releases/download/{{TAG}}/logicsat-windows-x86_64.exe) | {{WINDOWS_VALIDATION_EN}} |

Compare the SHA-256 digest of the downloaded file with [SHA256SUMS](https://github.com/Eriemon/LogicSAT/releases/download/{{TAG}}/SHA256SUMS). On Linux, make the file executable. Run `--version` and expect `LogicSAT {{VERSION}} native Rust`.

### Verification and limitations
{{TEST_COUNTS_PLATFORMS_AND_LIMITS_EN}}

## Quick check / 快速检查

```sh
sha256sum logicsat-linux-x86_64-musl
chmod +x logicsat-linux-x86_64-musl
./logicsat-linux-x86_64-musl --version
```

```powershell
Get-FileHash -Algorithm SHA256 .\logicsat-windows-x86_64.exe
.\logicsat-windows-x86_64.exe --version
```

[Source / 源码](https://github.com/Eriemon/LogicSAT/tree/{{TAG}}) · [Examples / 示例](https://github.com/Eriemon/LogicSAT/blob/{{TAG}}/docs/tests/complex_rtl/README.md) · [License / 许可证](https://github.com/Eriemon/LogicSAT/blob/{{TAG}}/LICENSE)
