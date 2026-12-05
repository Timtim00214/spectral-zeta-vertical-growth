# 复核记录

日期 2026-12-05。复核对象：`solution.txt` 的证明与 `lean/` 的 11 个模块。

## 1. 数学部分

按题目允许的极点集 `n/2 − j` 与谱 ζ 的正谱约定核对。以下每条都对照了原文（PDF 见文末）复算。

| 检查点 | 结论与依据 |
|---|---|
| LPS 核估计的代入 | 取 `t < n`，(7.1.6) 的参数为 `κ = n − t`、`r = 2`，得 `|h₁| ≤ C μ^{−n}⟨v⟩^{n−t}(1+|ln⟨v⟩−ln μ|)^{−2}`。与 `solution.txt` 第 19–23 行一致。`t > n` 分支给出 `O(1)`，不影响结论。 |
| 壳层求和 | 每个区间 `[μ₁e^k, μ₁e^{k+1})` 的 `Σ μ_j^{−n}` 由 Weyl 上界一致有界；对数权在壳层上不超过 `4(1+|L−k|)^{−2}`，对 `k` 求和一致有界。常数与 `v`、`L` 无关。 |
| LS 的维数 | (1.18) 中 `d` 即流形维数，取 `P = Δ_g`、`A = I`、`m = 0`、`d = n`，幂次为 `u^{n−k−1}`。 |
| 零模 | (1.19) 含零模态；去掉后密度只差 `(dim ker Δ)ρ(u)`，是 Schwartz 函数，不改变任何 `A_k`。 |
| `A₁ = 0` | (1.21) 后给出 `Res_{s=n−1} Z(s) = A₁`；题设极点集只允许 `n, n−2, …`，故 `A₁ = 0`，即 `u^{n−2}` 项为零。 |
| 留数 `A₀` | `A₀ = n·Vol(M)/((4π)^{n/2}Γ(n/2+1))`，与 Weyl 密度一致；本证明只用它有限。 |
| 分部积分 | `Z₀` 的三段拆分与 `c^{-z}N₀(c)` 的符号正确；上端项由 `N₀ = O(u^n)` 消失。 |
| 竖带常数 | 在 `Re z = t = n−2δ` 上：极点项 `|A₀|/|z−n| ≤ |A₀|/(2δ)`；尾项 `∫₁^∞ u^{−t}·C_E u^{n−3} du = C_E/(t−n+2) = C_E/(2(1−δ))`。两常数均随 `δ` 显式退化：`|A₀|/(2δ)` 在 `δ→0` 增大，`C_E/(2(1−δ))` 在 `δ→1` 增大；对每个固定 `δ∈(0,1)` 均有限，故结论逐 `δ` 成立（`δ→1` 时上界确实爆破，但不影响固定 `δ` 的命题）。 |
| 延拓 | `Re z > n` 上的等式由两边亚纯延拓的唯一性推到 `Re z > n−2`；所取直线避开极点，故可直接取值。 |
| 端点情形 | `n = 0` 无正谱；`n ≥ 1` 时 `t = n−2δ ∈ (n−2, n)`，两条估计同时可用。 |

除 `solution.txt` 第 5 行（`solution.tex` 第 17 行）`c` 的条件需收紧为 `c<1/2`（LPS §7.1 要求 `2c<1`）外，未发现其他数学错误；该处已修正。证明给出的指数 `2δ` 与题目的“存在 `κ`”相容。

## 2. Lean 部分

- 模块：11 个，源码在 `lean/`。`SpectralZetaComplete` 导入 `RouteA`、`SpectralZetaCore`、`ShellSum`；`HeatGrowth` 导入 `ZetaGrowth`、`GammaLower`、`MellinContinuation`；其余模块只依赖 `Mathlib`。
- 最终定理 `SpectralZetaComplete.spectral_zeta_isBigO_of_weyl`（`lean/SpectralZetaComplete.lean` 第 336–369 行）以抽象谱数据为前提：`hWeyl`、`hH_holo`、`hH_eq`、`hZ₁_holo`、`hZ₁_eq`、`h₁_bound`、`hZ_split`、`hZ₀_rep`、`hD_split`、连续性、余项界。**没有**真实流形、Laplacian、ζ 的定义或实例。
- 指数取 `2δ` 的构造在 `lean/SpectralZetaComplete.lean` 第 215 行，公开签名是存在量词 `κ`。
- 延拓部分（`Z_eq_Z₀A6_add_Z₁`，第 68–151 行）用辅助函数 `H(z) = (z−n)Z(z)` 与恒等/连通性定理绕过极点，没有在极点处直接取等。
- `lean/SpectralZetaCore.lean` 第 46 行从给定的核估计推出 `Z₁` 的竖直界；第 261–380 行**从** `hZ₀_rep` 推出 (A.6)，即形式化了拆分与逐项估计，但不验证几何上的分部积分本身。
- 因此机器检验覆盖的是"给定输入后的解析骨架"，与 `solution.txt` 的分工一致。

## 3. 复跑记录

本机：Lean 4.36.0 + Mathlib（git HEAD `57a7fed010852707da48a31fcae4edae58d8f4ba`），
每模块上限 8192 MiB / 90 秒 / 单线程。结果见 `lean/logs/`（完整构建输出在 `lean/build-log.txt`）：
- 11/11 模块 `rc=0`，脚本末行 `ALL ELEVEN MODULES OK`；
- 41 条 `#print axioms` 全部只有 `propext, Classical.choice, Quot.sound`；
- 无 `sorryAx`、无 `error:`；
- 11 个源文件的 SHA-256 在编译前后一致，且与 `zeta-growth-lean` 原件逐字节相同。

注意：`GammaLower` 与 `MellinContinuation` 自身没有 `#print axioms`，其结论由
`HeatGrowth` 中的定理覆盖；`SpectralZetaComplete` 不导入这两个文件，路线 A 的最终模块也不用它们。

源码 docstring 中的“解答/最终形式化解答”是简写；正式含义是“在 §2 所列谱输入下的条件定理”，以 `README.md` §边界 与本节为准。`SpectralZetaComplete.lean` 的最终定理是带存在量词 `κ` 的条件定理，不是原命题的无条件形式化。

## 4. 文献

- LPS：https://arxiv.org/abs/0803.4171v2 （§7.1、Lemma 7.1.5、Corollary 7.2.1）
- LS：https://arxiv.org/abs/1509.00198v1 （(1.18)、(1.19)、(1.21) 后）
