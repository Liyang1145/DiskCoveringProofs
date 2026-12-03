# n=11 独立复跑资产（2026-12-03）

两个压缩包包含冻结的证明源码、证书和复跑脚本，不含预编译 Lean 模块。

| 资产 | 验证范围 |
| --- | --- |
| [Lean 区间复跑包](n11-strict-global-37078-upper56-independent.tar.gz) | 任意圆心的严格下界 0.37078，以及显式覆盖上界 0.37998385311983868972226160613609321430871895615221531702。 |
| [0.373 精确整数复跑包](n11-joint-unrestricted-373-exact-verified-parts.tar.gz) | 任意圆心下排除半径 0.373。Python 3.10+ 标准库即可复跑；有 g++ 时也会运行独立 C++17 验证。不属于端到端 Lean 结果。 |

下载后在本目录执行 `sha256sum -c SHA256SUMS`。分别解压到独立目录：

- Lean：从配置好的 Lean 4.33.1 / Mathlib 工程执行 `lake env bash /absolute/path/to/extracted/replay.sh`。Mathlib 使用归档 `PROVENANCE.json` 中的固定版本；脚本串行构建并调用 `leanchecker -v CReplay37078`。
- 0.373：进入解压目录执行 `bash replay.sh`。包内 README 的 0.37070 是旧 Lean 检查点；本页另附的 Lean 包已复核到 0.37078。

这两套复跑不替代 C924 源证明，不证明原隔离根的精确最优性。参见 [n=11 进度](../../../cover11/README.md)。
