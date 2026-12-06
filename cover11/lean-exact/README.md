# n=11: exact global optimum in Lean / 11 圆盘覆盖的精确全局最优性

**2026-12-06.** Eleven congruent closed disks attain the smallest radius for covering the closed unit disk, and no placement of eleven disks of smaller radius can cover it. The centers are unrestricted points of the plane. The minimum is approximately **0.37998385311983869**.

本项目首次把一个圆盘覆盖阶数的精确全局最优性从原始覆盖命题一直形式化到 Lean 最终定理。这里证明的是任意圆心的全局下界和同一精确半径的可达性，不是只核验一个预定构型，也不是把某个有限小数当作答案。没有证明最优摆法唯一。

## Statement and verification

- Declaration: `N11IndependentRelease.FixedContact40.TinyHess.exact_global_value`. It identifies the infimum with the radius of an isolated, specified 40-variable algebraic contact and stationarity system. The enclosing rational endpoints differ by `10^-499`.
- `unique_optimal_value` is uniqueness of the **value**, not of the covering configurations.
- The final declaration passed ordinary Lean compilation and a separate `leanchecker -v` run. Its only axioms are Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. The proof does not rely on the legacy Python checker's acceptance.
- [Readable final Lean module](AN11ActualGlobalValue.lean). The full proof and all project-local imports are in the archive, rather than in this single entry module.

## Reproduce / 复跑

Download [the complete source replay archive](n11-exact-global-optimum-lean-replay.tar.gz). It contains 721 project modules, an ordered build script, source and verified-object digests, and checker records. No precompiled Lean objects are bundled. The repository copy omits absolute machine paths from two historical diagnostics; the proof sources and final verification records are unchanged.

- Archive SHA-256: `0ad43ec93d40fc9db2097d02fa1c0c7443a2f8bbac1f81a6f2292095f31a06c8`
- Lean 4.33.1 source revision: `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`
- Mathlib revision: `0df444a360eaa60ab8c11dca51a86af692955474`

Extract to a clean directory, then run from the pinned Mathlib checkout with its dependencies built:

```sh
lake env bash /absolute/path/to/extracted/REPLAY.sh
```

The script checks package hashes, rebuilds the project modules in dependency order and runs the separate checker on five entry modules. The release records check the actual compiled dependency graph; they do not claim that this exact public archive was independently cold-built from scratch at publication.

## Provenance

The prior [C924 source proof](../proof_bundle/research-2026/team-current/lead/N11-GLOBAL-OPTIMALITY-THEOREM.md) remains archived. This release documents the project's first complete Lean result for disk covering. It does not assert priority over other researchers' results or extend formalization claims to other values of n.
