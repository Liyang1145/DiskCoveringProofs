# n=11｜精确全局最优性（Lean）

**当前结论（2026-12-06）：** 11 个等半径闭圆盘覆盖单位闭圆盘的最小半径约为 **0.37998385311983869**。圆心可在平面任意位置。Lean 证明了精确值可达，并排除了任意摆法使用更小半径的可能。通过独立检查器；并未断言最优构型唯一。

- [最终声明、核验范围与完整复跑包](lean-exact/README.md)
- [Lean 最终定理](lean-exact/AN11ActualGlobalValue.lean)
- [早期 C924 书面证明](proof_bundle/research-2026/team-current/lead/N11-GLOBAL-OPTIMALITY-THEOREM.md)

以下为历史阶段记录。它不再代表当前 Lean 完成状态。

## 2026-10-28 形式化能量进度 / energy formalization

新增包：[`assets/replay/n11-wip/energy-stage1-20261028/`](../assets/replay/n11-wip/energy-stage1-20261028/HANDOFF.md)

* 已内核付清：**815 / 2386** 个 energy terminal（此前 310），remaining **1571**；
  根 `9321A97F790D6DA2BFD5232A1761E0FDE92FD25DC0CFBEB77A067EC14406ED03`；
* 第二阶段 1182 个包的 57 个模块与 8 个子聚合 **全部 exit 0**，顶层合并与 dispatch 待做；
* **未付**：七类 Q0/Q1 排除（0/7）、剩余 389 个 energy（354 方法失败 + 35 未入普查）、
  以及 SAME `sourceRoot 6` 任意圆心闭圆盘定理本身；C450 36/36、sharp 120/120 不变。

## 2026-11-08 资产整合

[统一入口与维护者复验范围](../docs/PROOF-ASSET-INTEGRATION-20261108.md)记录 PR #4 的全部归档材料和当前验证范围。原权威证明及限定保留。

---

## 2026-12-03｜阶段记录：区间与精确整数下界

本轮验证的是：用 11 个等半径闭圆盘覆盖单位闭圆盘，圆心可取平面任意点。记最小可行半径为 $R_{11}$。本节是独立验证进度，不替换上方 C924 源证明，也不宣称原隔离根的全局最优性已在 Lean 中完成。

| 验证方式 | 已验证结论 | 范围 |
| --- | --- | --- |
| Lean 4.33.1 | $0.37078 < R_{11} \le 0.37998385311983868972226160613609321430871895615221531702$ | 下界覆盖任意圆心；上界用 11 个显式有理圆心覆盖整个单位圆盘。 |
| 精确整数复跑（Python / C++） | $R_{11} > 0.373$ | 排除半径 0.373 下任意 11 圆心布局；单独的计算机辅助验证，尚未整体移植到 Lean。 |

- **Lean 复核**：定理 `N11Formalization.VerifiedEndpoints.unrestricted_37078_upper56` 从源码独立构建，并通过 `leanchecker -v CReplay37078`。关键定理只依赖 `propext`、`Classical.choice`、`Quot.sound`。Mathlib 固定于 `0df444a360eaa60ab8c11dca51a86af692955474`。
- **0.373 复跑**：验证覆盖恰有 9 个或 10 个圆盘接触单位圆边界的两类布局。独立冷复跑完成，耗时约 3 分 49 秒；C++ 路径检查了 15,165,796 个外圈圆心参数盒，判定不使用浮点数。
- **复现范围**：[两套冻结复跑包及下载校验](../assets/replay/n11-independent-20261203/README.md)已入库。现有的 `python tools/check_math.py n11` 不会复跑上面两个端点。
- **下一步**：把 0.373 的整数分区证书分块导入 Lean，补齐从原覆盖命题到全部分支的归约，再独立复核总定理。即使完成这一步，也仍需证明下界达到原隔离根，才能完成精确最优值形式化。
