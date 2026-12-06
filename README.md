<!-- SPDX-License-Identifier: MIT -->
# DiskCoveringProofs

[![Archived snapshot DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23344751.svg)](https://doi.org/10.5281/zenodo.23344751)

## 11 equal disks: exact global optimum proved in Lean
## 11 个等圆覆盖单位圆盘：精确全局最优性已在 Lean 中证明

The least radius for eleven congruent closed disks to cover the closed unit disk is approximately **0.37998385311983869**. Lean proves both halves of the result: some placement attains the exact radius, and **every** placement fails to cover at a smaller radius. The centers are unrestricted. The exact answer is characterized by an isolated algebraic system, not by rounding.

这是本项目首个完整的圆盘覆盖 Lean 定理。突破不只是算出更多位小数，而是把「这组圆能覆盖」和「无论怎么摆，更小都不行」接到了同一个精确半径上。最终定理通过 Lean 编译和独立检查器复核。结论是最优半径，不是所有最优摆法都一样。

- [Theorem, validation scope, and replay instructions / 定理、核验范围与复跑说明](cover11/lean-exact/README.md)
- [Final Lean theorem / Lean 最终定理](cover11/lean-exact/AN11ActualGlobalValue.lean)
- [Complete replay archive / 完整源码与复跑包](cover11/lean-exact/n11-exact-global-optimum-lean-replay.tar.gz)
- [Earlier n=11 proof and checkpoints / 既有证明与阶段记录](cover11/README.md)

[![Eleven-disk covering configuration](assets/configurations/n11.svg)](assets/configurations/n11.svg)

The drawing is illustrative. The Lean result, rather than the displayed centers or image, certifies global optimality.

## The problem / 问题

For the closed unit disk $D$, find the smallest common radius of $n$ disks whose union contains $D$:
$$
r_D(n)=\inf_{c_1,\ldots,c_n\in\mathbb R^2}\max_{x\in D}\min_i\lVert x-c_i\rVert.
$$

## Other orders / 其他阶数

These are archived source-proof results with their own stated verification scopes. The complete Lean claim on this page applies to **n=11 only**. Values shown are rounded.

| $n$ | Radius rounded to 20 decimal places | Exact object / 精确对象 | Source status / 原来源状态 |
|---|---|---|---|
| 12 | $0.36110296374450864411$ | Boxed algebraic solution $F=G=H=T=0$, radius coordinate / 四方程隔离根 | [Global source proof `C1141`](cover12/README.md) · [Independent proof and replay](cover12/proof_bundle/independent-2026-11/proof.md) |
| 14 | $0.33173203427623412256$ | Boxed $F=G=H=0$ root with positive radical branches / 正根分支隔离根 | [Global source proof `C1372`](cover14/README.md) / 全局源证明 |
| 21 | $0.26284507240358458065$ | Square root of boxed core-system radius-squared coordinate / 核心系统隔离根 | [Historical complete global delivery](cover21/README.md), recheck scope retained. / 保留复查范围 |
| 22 | $0.25325145983509235808$ | $\sqrt{t_*}$, isolated root of $29t^3-55t^2+19t-1$ / 三次方程的平方半径根 | [Historical complete global delivery](cover22/README.md), recheck scope retained. / 保留复查范围 |
| 23 | $0.24995377658605018325$ | Square root of boxed core-system radius-squared coordinate / 核心系统隔离根 | [Accepted global source proof](cover23/README.md) / 已接受全局源证明 |
| 24 | $0.24530165016852390995$ | Square root of boxed core-system radius-squared coordinate / 核心系统隔离根 | [Accepted global source proof](cover24/README.md) / 已接受全局源证明 |
| 25 | $0.23914631173810026822$ | $1/(\sqrt6+\sqrt3)$ | [Accepted global source proof](cover25/README.md), original qualification retained. / 保留接受件限定 |
| 26 | $0.23470009040044823962$ | Radius coordinate of an isolated three-variable root / 三变量隔离根的半径坐标 | [Independent exact global proof replayed](cover26/REPLAY-20261112.md) / 独立全局证明已复验 |

### Current bounds / 当前已证界

| $n$ | Global lower bound / 全局下界 | Certified covering radius / 已证构造上界 | Scope / 状态 |
|---:|---:|---:|---|
| 27 | $0.224645$ | $\rho_{27}\approx0.23079558957419143671$ | [Exact construction and local optimality](cover27/README.md); global optimum open in this package / 全局最优性待证明 |
| 28 | $0.220001$ | $0.225724991191$ | [Rational cover and area bound](cover28/README.md); global optimum open in this package / 全局最优性待证明 |


## Read and reproduce / 阅读与复现

- [Start here](START_HERE.md) and [project state](PROJECT_STATE.json) identify the current proof, archived materials and open work by order.
- The [mathematical guide](docs/MATHEMATICAL_GUIDE.md), [notation](docs/NOTATION.md), and [configuration atlas](docs/CONFIGURATIONS.md) explain the archived proof families and drawings.
- `python tools/check_math.py n11` and `python tools/check_math.py n12` remain useful arithmetic cross-checks. Neither command runs the new Lean proof; use the [pinned Lean replay](cover11/lean-exact/README.md) for that.
- See [delivery scope](docs/DELIVERY_SCOPE.md), [provenance](docs/PROVENANCE.md), and [frozen replay assets](docs/FROZEN_REPLAY_ASSETS.md) for earlier archives and asset limitations.

## Citation and licensing / 引用与许可

Cite this repository at a fixed commit for the new Lean result; the DOI above identifies an earlier archived snapshot. The repository's [license scope](docs/LICENSE_SCOPE.md) and attribution for prior and third-party materials remain unchanged.
