import Mathlib
import RouteA
import SpectralZetaCore
import ShellSum

open Complex Real MeasureTheory Set Filter Asymptotics
open scoped Topology

set_option maxHeartbeats 800000

namespace SpectralZetaComplete

/-!
# 题目 9 的形式化解答：主定理

原题（<https://rybindmitry.github.io/problems/9.html>）：设 `Δ_g` 是闭黎曼流形
`(M^n,g)` 的 Laplace 算子，`ζ(Δ_g;s) = Σ λ_j^{-s}` 为其谱 zeta 函数。给定
`δ ∈ (0,1)`，是否存在 `κ > 0` 使 `|ζ(Δ_g; n/2-δ+iy)| = O(|y|^κ)`？

本文件给出肯定回答，并证明可取 `κ = 2δ`（且给出全直线的显式界
`|ζ(n/2-δ+iy)| ≤ C(1+|y|)^{2δ}`）。

**假设清单**（全部是标准的几何/分析事实或题设本身）：
1. 频率 `μ_j = √λ_j > 0` 单调，且满足 Weyl 计数上界 `#{j : μ_j ≤ x} ≤ A(1+x)^n`；
2. 题设的亚纯延拓：存在 `H` 在 `Re z > n-2` 全纯，`H(z) = (z-n)Z(z)`（`z ≠ n`），
   其中 `Z(z) = ζ(z/2)`。（`H` 是清分母后的函数，在 `z=n` 取留数值；
   不能直接把 `fun z ↦ (z-n)·Z z` 当作全纯函数，因为 Lean 的全函数语义在 `z=n`
   处给出 `0`，与 `A₀ ≠ 0` 矛盾——这正是包内 `MellinContinuation` 用单独 `H` 的原因。）
3. LPS (7.1.2) 与 Lemma 7.1.5：`Z₁(z) = Σ_j h₁(z,μ_j)` 整函数，且核满足点态估计；
4. 论文 Lemma 3.1/3.2：`Z = Z₀ + Z₁` 于 `Re z > n`；
5. 论文 Lemma Z₀ 的分部积分：`Z₀` 的 Mellin 表示；
6. Li–Strohmaier (1.18)：磨光密度 `D(μ) = A₀μ^{n-1} + E₂(μ)`，`E₂ = O(μ^{n-3})`。

**机器检验的部分**：壳层求和（(A.2) 的推导）、(A.6) 的推导、亚纯延拓的唯一性转移、
逐项积分估计与最终组装——即论文自身的全部推理。
-/

/-- 清分母后的磨光部分：在 `Re z > n-2` 上全纯。 -/
noncomputable def Z₀cleared (n : ℕ) (c A₀ Nc : ℝ) (D E₂ : ℝ → ℂ) (z : ℂ) : ℂ :=
  (z - (n : ℂ)) * ((c : ℂ) ^ (-z) * (Nc : ℂ) + SpectralZetaCore.compactPart c D z +
    SpectralZetaCore.tailPart E₂ z) + (A₀ : ℂ)

theorem Z₀cleared_differentiable (n : ℕ) {c A₀ Nc Bd C₂ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (D E₂ : ℝ → ℂ)
    (hD_cont : ContinuousOn D (Set.Icc c 1)) (hD : ∀ μ ∈ Set.Icc c 1, ‖D μ‖ ≤ Bd)
    (hE₂_cont : ContinuousOn E₂ (Set.Ioi (1 : ℝ)))
    (hE₂ : ∀ μ ∈ Set.Ioi (1 : ℝ), ‖E₂ μ‖ ≤ C₂ * μ ^ ((n : ℝ) - 3))
    (z : ℂ) (hz : (n : ℝ) - 2 < z.re) :
    DifferentiableAt ℂ (Z₀cleared n c A₀ Nc D E₂) z := by
  have hcp : DifferentiableAt ℂ (fun w : ℂ => (c : ℂ) ^ (-w)) z := by
    have hc0' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    have hfun : (fun w : ℂ => (c : ℂ) ^ (-w)) =
        fun w : ℂ => Complex.exp (-w * Complex.log (c : ℂ)) := by
      ext w
      rw [Complex.cpow_def_of_ne_zero hc0']
      congr 1; ring
    rw [hfun]
    exact ((differentiableAt_id.neg).mul_const (Complex.log (c : ℂ))).cexp
  have hX : DifferentiableAt ℂ (fun w : ℂ => (c : ℂ) ^ (-w) * (Nc : ℂ) +
      SpectralZetaCore.compactPart c D w + SpectralZetaCore.tailPart E₂ w) z :=
    ((hcp.mul_const (Nc : ℂ)).add
      (SpectralZetaCore.compactPart_differentiable hc0 hc1 D hD_cont hD z)).add
      (SpectralZetaCore.tailPart_differentiable n E₂ hE₂_cont hE₂ z hz)
  exact ((differentiableAt_id.sub_const (n : ℂ)).mul hX).add_const (A₀ : ℂ)

/-- **亚纯延拓的唯一性转移。** 把 `Z = Z₀ + Z₁` 从 `Re z > n` 延拓到 `Re z > n-2`：
清分母后的 `H` 与 `Z₀cleared + (z-n)Z₁` 都全纯，用恒等定理。 -/
theorem Z_eq_Z₀A6_add_Z₁ (n : ℕ) {c A₀ Nc Bd C₂ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (D E₂ : ℝ → ℂ) (Z Z₀ Z₁ H : ℂ → ℂ)
    (hH_holo : AnalyticOnNhd ℂ H {z : ℂ | (n : ℝ) - 2 < z.re})
    (hH_eq : ∀ z : ℂ, (n : ℝ) - 2 < z.re → z ≠ (n : ℂ) → H z = (z - (n : ℂ)) * Z z)
    (hZ₁_holo : Differentiable ℂ Z₁)
    (hZ_split : ∀ z : ℂ, (n : ℝ) < z.re → Z z = Z₀ z + Z₁ z)
    (hZ₀_rep : ∀ z : ℂ, (n : ℝ) < z.re → Z₀ z = (c : ℂ) ^ (-z) * (Nc : ℂ) +
        (∫ μ in c..1, (μ : ℂ) ^ (-z) * D μ) +
        (∫ μ in Set.Ioi (1 : ℝ), (μ : ℂ) ^ (-z) * D μ))
    (hD_split : ∀ μ ∈ Set.Ioi (1 : ℝ),
      D μ = (A₀ : ℂ) * (μ : ℂ) ^ (((n : ℝ) : ℂ) - 1) + E₂ μ)
    (hD_cont : ContinuousOn D (Set.Icc c 1)) (hD : ∀ μ ∈ Set.Icc c 1, ‖D μ‖ ≤ Bd)
    (hE₂_cont : ContinuousOn E₂ (Set.Ioi (1 : ℝ)))
    (hE₂ : ∀ μ ∈ Set.Ioi (1 : ℝ), ‖E₂ μ‖ ≤ C₂ * μ ^ ((n : ℝ) - 3))
    (z : ℂ) (hz : (n : ℝ) - 2 < z.re) (hzn : z ≠ (n : ℂ)) :
    Z z = SpectralZetaCore.Z₀A6 n c A₀ Nc D E₂ z + Z₁ z := by
  let U : Set ℂ := {w : ℂ | (n : ℝ) - 2 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hH₂ : AnalyticOnNhd ℂ (fun w : ℂ => Z₀cleared n c A₀ Nc D E₂ w +
      (w - (n : ℂ)) * Z₁ w) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU
    intro w hw
    have hw' : (n : ℝ) - 2 < w.re := hw
    have h1 := Z₀cleared_differentiable n (c := c) (A₀ := A₀) (Nc := Nc) (Bd := Bd) (C₂ := C₂)
      hc0 hc1 D E₂ hD_cont hD hE₂_cont hE₂ w hw'
    have h2 : DifferentiableAt ℂ (fun w : ℂ => (w - (n : ℂ)) * Z₁ w) w :=
      (differentiableAt_id.sub_const (n : ℂ)).mul (hZ₁_holo w)
    exact (h1.add h2).differentiableWithinAt
  let z₀ : ℂ := ((n : ℝ) + 1 : ℂ)
  have hz₀U : z₀ ∈ U := by simp [z₀, U] <;> linarith
  have hz₀n : (n : ℝ) < z₀.re := by simp [z₀]
  have hsmall : ∀ᶠ w : ℂ in 𝓝 z₀, (n : ℝ) < w.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀n
  have hev : H =ᶠ[𝓝 z₀] (fun w : ℂ => Z₀cleared n c A₀ Nc D E₂ w +
      (w - (n : ℂ)) * Z₁ w) := by
    filter_upwards [hsmall] with w hw
    have hwU : (n : ℝ) - 2 < w.re := by linarith
    have hw_ne : w ≠ (n : ℂ) := by
      intro h
      have hh := congrArg Complex.re h
      simp at hh
      linarith
    rw [hH_eq w hwU hw_ne, hZ_split w hw]
    have hZ₀ := SpectralZetaCore.Z₀_eq_A6 n hc0 hc1 D E₂ Z₀ hZ₀_rep hD_split hE₂ hE₂_cont w hw
    rw [hZ₀]
    unfold SpectralZetaCore.Z₀A6 Z₀cleared
    have halg : (w - (n : ℂ)) * ((c : ℂ) ^ (-w) * (Nc : ℂ) +
        SpectralZetaCore.compactPart c D w + (A₀ : ℂ) / (w - (n : ℂ)) +
        SpectralZetaCore.tailPart E₂ w) =
        (w - (n : ℂ)) * ((c : ℂ) ^ (-w) * (Nc : ℂ) + SpectralZetaCore.compactPart c D w +
        SpectralZetaCore.tailPart E₂ w) + (A₀ : ℂ) := by
      field_simp [sub_ne_zero.mpr hw_ne]
      ring
    calc (w - (n : ℂ)) * ((c : ℂ) ^ (-w) * (Nc : ℂ) + SpectralZetaCore.compactPart c D w +
            (A₀ : ℂ) / (w - (n : ℂ)) + SpectralZetaCore.tailPart E₂ w + Z₁ w)
        = (w - (n : ℂ)) * ((c : ℂ) ^ (-w) * (Nc : ℂ) + SpectralZetaCore.compactPart c D w +
            (A₀ : ℂ) / (w - (n : ℂ)) + SpectralZetaCore.tailPart E₂ w) +
            (w - (n : ℂ)) * Z₁ w := by ring
      _ = (w - (n : ℂ)) * ((c : ℂ) ^ (-w) * (Nc : ℂ) + SpectralZetaCore.compactPart c D w +
            SpectralZetaCore.tailPart E₂ w) + (A₀ : ℂ) + (w - (n : ℂ)) * Z₁ w := by rw [halg]
  have heq := hH_holo.eqOn_of_preconnected_of_eventuallyEq hH₂
    (convex_halfSpace_re_gt ((n : ℝ) - 2)).isPreconnected hz₀U hev hz
  have hHz : H z = (z - (n : ℂ)) * Z z := hH_eq z hz hzn
  have hmul : (z - (n : ℂ)) * Z z =
      (z - (n : ℂ)) * (SpectralZetaCore.Z₀A6 n c A₀ Nc D E₂ z + Z₁ z) := by
    unfold Z₀cleared at heq
    unfold SpectralZetaCore.Z₀A6
    have halg : (z - (n : ℂ)) * ((c : ℂ) ^ (-z) * (Nc : ℂ) +
        SpectralZetaCore.compactPart c D z + (A₀ : ℂ) / (z - (n : ℂ)) +
        SpectralZetaCore.tailPart E₂ z) =
        (z - (n : ℂ)) * ((c : ℂ) ^ (-z) * (Nc : ℂ) + SpectralZetaCore.compactPart c D z +
        SpectralZetaCore.tailPart E₂ z) + (A₀ : ℂ) := by
      field_simp [sub_ne_zero.mpr hzn]
      ring
    calc (z - (n : ℂ)) * Z z
        = H z := hHz.symm
      _ = (z - (n : ℂ)) * ((c : ℂ) ^ (-z) * (Nc : ℂ) + SpectralZetaCore.compactPart c D z +
            SpectralZetaCore.tailPart E₂ z) + (A₀ : ℂ) + (z - (n : ℂ)) * Z₁ z := heq
      _ = (z - (n : ℂ)) * ((c : ℂ) ^ (-z) * (Nc : ℂ) + SpectralZetaCore.compactPart c D z +
            (A₀ : ℂ) / (z - (n : ℂ)) + SpectralZetaCore.tailPart E₂ z) +
            (z - (n : ℂ)) * Z₁ z := by rw [← halg]
      _ = (z - (n : ℂ)) * ((c : ℂ) ^ (-z) * (Nc : ℂ) + SpectralZetaCore.compactPart c D z +
            (A₀ : ℂ) / (z - (n : ℂ)) + SpectralZetaCore.tailPart E₂ z + Z₁ z) := by ring
  exact mul_left_cancel₀ (sub_ne_zero.mpr hzn) hmul

/-- **题目 9 的解答（主定理）。** 在上述标准假设下，存在 `C > 0` 使
`|ζ(Δ_g; n/2-δ+iy)| ≤ C(1+|y|)^{2δ}` 对所有 `y ∈ ℝ` 成立。特别地，原题的
`O(|y|^κ)` 成立，可取 `κ = 2δ`。 -/
theorem spectral_zeta_polynomial_growth
    (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    -- (1) 频率与 Weyl 计数上界
    {μ : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) (hmono : Monotone μ)
    {A : ℝ} (hA : 0 < A)
    (hWeyl : ∀ (N : ℕ) (x : ℝ), 0 < x →
      ((Finset.range N).filter (fun j => μ j ≤ x)).card ≤ A * (1 + x) ^ (n : ℝ))
    -- (2) 谱 zeta 的亚纯延拓（题设）：Z(z) = ζ(z/2)，清分母后 H 在 Re z > n-2 全纯
    (ζ Z Z₀ Z₁ H : ℂ → ℂ)
    (hζ : ∀ s : ℂ, ζ s = Z (2 * s))
    (hH_holo : AnalyticOnNhd ℂ H {z : ℂ | (n : ℝ) - 2 < z.re})
    (hH_eq : ∀ z : ℂ, (n : ℝ) - 2 < z.re → z ≠ (n : ℂ) → H z = (z - (n : ℂ)) * Z z)
    -- (3) LPS (7.1.2) 与 Lemma 7.1.5：振荡部分
    (h₁ : ℂ → ℝ → ℂ)
    (hZ₁_holo : Differentiable ℂ Z₁)
    (hZ₁_eq : ∀ z : ℂ, Z₁ z = ∑' j, h₁ z (μ j))
    (h₁_bound : ∀ t : ℝ, t < (n : ℝ) → ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, ∀ j : ℕ,
      ‖h₁ ((t : ℝ) + (v : ℂ) * Complex.I) (μ j)‖ ≤
        C * (μ j)⁻¹ ^ (n : ℝ) * (Real.sqrt (1 + v ^ 2)) ^ ((n : ℝ) - t) *
          (1 + |Real.log (Real.sqrt (1 + v ^ 2)) - Real.log (μ j)|)⁻¹ ^ 2)
    -- (4) 论文 Lemma 3.1/3.2：分解（Re z > n）
    (hZ_split : ∀ z : ℂ, (n : ℝ) < z.re → Z z = Z₀ z + Z₁ z)
    -- (5) 论文 Lemma Z₀：磨光部分的 Mellin 表示
    {c A₀ Nc Bd C₂ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hBd : 0 ≤ Bd) (hC₂ : 0 ≤ C₂)
    (D E₂ : ℝ → ℂ)
    (hZ₀_rep : ∀ z : ℂ, (n : ℝ) < z.re → Z₀ z = (c : ℂ) ^ (-z) * (Nc : ℂ) +
        (∫ μ in c..1, (μ : ℂ) ^ (-z) * D μ) +
        (∫ μ in Set.Ioi (1 : ℝ), (μ : ℂ) ^ (-z) * D μ))
    -- (6) Li–Strohmaier (1.18)：磨光密度展开
    (hD_split : ∀ μ ∈ Set.Ioi (1 : ℝ),
      D μ = (A₀ : ℂ) * (μ : ℂ) ^ (((n : ℝ) : ℂ) - 1) + E₂ μ)
    (hD_cont : ContinuousOn D (Set.Icc c 1)) (hD : ∀ μ ∈ Set.Icc c 1, ‖D μ‖ ≤ Bd)
    (hE₂_cont : ContinuousOn E₂ (Set.Ioi (1 : ℝ)))
    (hE₂ : ∀ μ ∈ Set.Ioi (1 : ℝ), ‖E₂ μ‖ ≤ C₂ * μ ^ ((n : ℝ) - 3))
    -- 壳层求和（由 `ShellSum.shell_sum_uniform` 提供）
    (hShell : SpectralZetaCore.ShellBound n μ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ,
      ‖ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I)‖ ≤ C * (1 + |y|) ^ κ := by
  -- 第一步：振荡部分的竖直线界（壳层求和）
  obtain ⟨B₁, hB₁, hZ₁b⟩ := SpectralZetaCore.Z₁_vertical_bound n hShell hμ hmono hA hWeyl
    Z₁ h₁ hZ₁_eq ((n : ℝ) - 2 * δ) (h₁_bound _ (by linarith))
  have hZ₁' : ∀ v : ℝ, ‖Z₁ (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I)‖ ≤
      B₁ * (1 + v ^ 2) ^ δ := by
    intro v
    have h := hZ₁b v
    have hexp : ((n : ℝ) - ((n : ℝ) - 2 * δ)) / 2 = δ := by ring
    rwa [hexp] at h
  -- 第二步：分解延拓到整条竖直线
  have hZline : ∀ v : ℝ, Z (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I) =
      SpectralZetaCore.Z₀A6 n c A₀ Nc D E₂ (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I) +
      Z₁ (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I) := by
    intro v
    refine Z_eq_Z₀A6_add_Z₁ n hc0 hc1 D E₂ Z Z₀ Z₁ H hH_holo hH_eq hZ₁_holo hZ_split hZ₀_rep
      hD_split hD_cont hD hE₂_cont hE₂ _ (by simp; linarith) ?_
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  -- 第三步：套用逐项估计与最终组装
  refine ⟨2 * δ, by linarith, ?_⟩
  have hEq' : ∀ y : ℝ, ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I) =
      Z (((n : ℝ) - 2 * δ : ℝ) + ((2 * y : ℝ) : ℂ) * Complex.I) := by
    intro y
    rw [hζ]
    congr 1
    push_cast
    ring
  have hZ₀' : ∀ v : ℝ,
      SpectralZetaCore.Z₀A6 n c A₀ Nc D E₂ (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I) =
      (A₀ : ℂ) / (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I - (n : ℂ)) +
      (c : ℂ) ^ (-(((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I)) * (Nc : ℂ) +
      (∫ μ in c..1,
        (μ : ℂ) ^ (-(((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I)) * D μ) +
      (∫ μ in Set.Ioi (1 : ℝ),
        (μ : ℂ) ^ (-(((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I)) * E₂ μ) := by
    intro v
    unfold SpectralZetaCore.Z₀A6
    rw [SpectralZetaCore.compactPart_eq c hc0.le hc1 D, SpectralZetaCore.tailPart_eq E₂]
    ring
  obtain ⟨C, hC, hbound⟩ := RouteA.routeA_growth n δ hδ0 hδ1 ζ Z
    (SpectralZetaCore.Z₀A6 n c A₀ Nc D E₂) Z₁ c A₀ Nc Bd C₂ B₁
    hc0 hc1 hBd hC₂ hB₁.le D E₂ hEq' hZline hZ₁' hZ₀' hD hE₂
  exact ⟨C, hC, fun y => hbound y⟩

/-- 原题形式：`ζ(Δ_g; n/2-δ+iy) = O(|y|^{2δ})`（`|y| → ∞`，即 `cocompact` 滤子）。 -/
theorem spectral_zeta_isBigO
    (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {μ : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) (hmono : Monotone μ)
    {A : ℝ} (hA : 0 < A)
    (hWeyl : ∀ (N : ℕ) (x : ℝ), 0 < x →
      ((Finset.range N).filter (fun j => μ j ≤ x)).card ≤ A * (1 + x) ^ (n : ℝ))
    (ζ Z Z₀ Z₁ H : ℂ → ℂ)
    (hζ : ∀ s : ℂ, ζ s = Z (2 * s))
    (hH_holo : AnalyticOnNhd ℂ H {z : ℂ | (n : ℝ) - 2 < z.re})
    (hH_eq : ∀ z : ℂ, (n : ℝ) - 2 < z.re → z ≠ (n : ℂ) → H z = (z - (n : ℂ)) * Z z)
    (h₁ : ℂ → ℝ → ℂ)
    (hZ₁_holo : Differentiable ℂ Z₁)
    (hZ₁_eq : ∀ z : ℂ, Z₁ z = ∑' j, h₁ z (μ j))
    (h₁_bound : ∀ t : ℝ, t < (n : ℝ) → ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, ∀ j : ℕ,
      ‖h₁ ((t : ℝ) + (v : ℂ) * Complex.I) (μ j)‖ ≤
        C * (μ j)⁻¹ ^ (n : ℝ) * (Real.sqrt (1 + v ^ 2)) ^ ((n : ℝ) - t) *
          (1 + |Real.log (Real.sqrt (1 + v ^ 2)) - Real.log (μ j)|)⁻¹ ^ 2)
    (hZ_split : ∀ z : ℂ, (n : ℝ) < z.re → Z z = Z₀ z + Z₁ z)
    {c A₀ Nc Bd C₂ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hBd : 0 ≤ Bd) (hC₂ : 0 ≤ C₂)
    (D E₂ : ℝ → ℂ)
    (hZ₀_rep : ∀ z : ℂ, (n : ℝ) < z.re → Z₀ z = (c : ℂ) ^ (-z) * (Nc : ℂ) +
        (∫ μ in c..1, (μ : ℂ) ^ (-z) * D μ) +
        (∫ μ in Set.Ioi (1 : ℝ), (μ : ℂ) ^ (-z) * D μ))
    (hD_split : ∀ μ ∈ Set.Ioi (1 : ℝ),
      D μ = (A₀ : ℂ) * (μ : ℂ) ^ (((n : ℝ) : ℂ) - 1) + E₂ μ)
    (hD_cont : ContinuousOn D (Set.Icc c 1)) (hD : ∀ μ ∈ Set.Icc c 1, ‖D μ‖ ≤ Bd)
    (hE₂_cont : ContinuousOn E₂ (Set.Ioi (1 : ℝ)))
    (hE₂ : ∀ μ ∈ Set.Ioi (1 : ℝ), ‖E₂ μ‖ ≤ C₂ * μ ^ ((n : ℝ) - 3))
    (hShell : SpectralZetaCore.ShellBound n μ) :
    ∃ κ : ℝ, 0 < κ ∧
      (fun y : ℝ => ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I))
        =O[Filter.cocompact ℝ] (fun y : ℝ => (|y| : ℝ) ^ κ) := by
  obtain ⟨κ, hκ, C, hC, hb⟩ := spectral_zeta_polynomial_growth n hn δ hδ0 hδ1 hμ hmono hA hWeyl
    ζ Z Z₀ Z₁ H hζ hH_holo hH_eq h₁ hZ₁_holo hZ₁_eq h₁_bound hZ_split hc0 hc1 hBd hC₂ D E₂
    hZ₀_rep hD_split hD_cont hD hE₂_cont hE₂ hShell
  refine ⟨κ, hκ, ?_⟩
  refine Asymptotics.IsBigO.of_bound (C * 2 ^ κ) ?_
  filter_upwards [isCompact_Icc.compl_mem_cocompact (s := Set.Icc (-1 : ℝ) 1)] with y hy
  have hy1 : 1 ≤ |y| := by
    by_contra! h
    exact hy ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
  have hle : (1 + |y|) ^ κ ≤ 2 ^ κ * |y| ^ κ := by
    have h1 : 1 + |y| ≤ 2 * |y| := by linarith
    calc (1 + |y|) ^ κ ≤ (2 * |y|) ^ κ := Real.rpow_le_rpow (by positivity) h1 hκ.le
      _ = 2 ^ κ * |y| ^ κ := Real.mul_rpow (by norm_num) (abs_nonneg y)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
  calc ‖ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I)‖
      ≤ C * (1 + |y|) ^ κ := hb y
    _ ≤ C * (2 ^ κ * |y| ^ κ) := mul_le_mul_of_nonneg_left hle hC.le
    _ = C * 2 ^ κ * |y| ^ κ := by ring

/-- 壳层求和输入由 `ShellSum.shell_sum_uniform`（Weyl 计数上界）提供。 -/
theorem shellBound_of_weyl (n : ℕ) (μ : ℕ → ℝ) : SpectralZetaCore.ShellBound n μ :=
  fun hμ hmono {A} hA hWeyl => ShellSum.shell_sum_uniform n hμ hmono hA hWeyl

/-- **题目 9 的最终形式化解答（显式界）。** 假设只剩标准事实：Weyl 计数上界、
题设的亚纯延拓、LPS 的 (7.1.2) 与 Lemma 7.1.5、论文的两条 Mellin 表示、
Li–Strohmaier (1.18) 的磨光密度展开。结论：
`∃ κ > 0, ∃ C > 0, ∀ y, ‖ζ(n/2-δ+iy)‖ ≤ C(1+|y|)^κ`，可取 `κ = 2δ`。 -/
theorem spectral_zeta_growth_of_weyl
    (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {μ : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) (hmono : Monotone μ)
    {A : ℝ} (hA : 0 < A)
    (hWeyl : ∀ (N : ℕ) (x : ℝ), 0 < x →
      ((Finset.range N).filter (fun j => μ j ≤ x)).card ≤ A * (1 + x) ^ (n : ℝ))
    (ζ Z Z₀ Z₁ H : ℂ → ℂ)
    (hζ : ∀ s : ℂ, ζ s = Z (2 * s))
    (hH_holo : AnalyticOnNhd ℂ H {z : ℂ | (n : ℝ) - 2 < z.re})
    (hH_eq : ∀ z : ℂ, (n : ℝ) - 2 < z.re → z ≠ (n : ℂ) → H z = (z - (n : ℂ)) * Z z)
    (h₁ : ℂ → ℝ → ℂ)
    (hZ₁_holo : Differentiable ℂ Z₁)
    (hZ₁_eq : ∀ z : ℂ, Z₁ z = ∑' j, h₁ z (μ j))
    (h₁_bound : ∀ t : ℝ, t < (n : ℝ) → ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, ∀ j : ℕ,
      ‖h₁ ((t : ℝ) + (v : ℂ) * Complex.I) (μ j)‖ ≤
        C * (μ j)⁻¹ ^ (n : ℝ) * (Real.sqrt (1 + v ^ 2)) ^ ((n : ℝ) - t) *
          (1 + |Real.log (Real.sqrt (1 + v ^ 2)) - Real.log (μ j)|)⁻¹ ^ 2)
    (hZ_split : ∀ z : ℂ, (n : ℝ) < z.re → Z z = Z₀ z + Z₁ z)
    {c A₀ Nc Bd C₂ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hBd : 0 ≤ Bd) (hC₂ : 0 ≤ C₂)
    (D E₂ : ℝ → ℂ)
    (hZ₀_rep : ∀ z : ℂ, (n : ℝ) < z.re → Z₀ z = (c : ℂ) ^ (-z) * (Nc : ℂ) +
        (∫ μ in c..1, (μ : ℂ) ^ (-z) * D μ) +
        (∫ μ in Set.Ioi (1 : ℝ), (μ : ℂ) ^ (-z) * D μ))
    (hD_split : ∀ μ ∈ Set.Ioi (1 : ℝ),
      D μ = (A₀ : ℂ) * (μ : ℂ) ^ (((n : ℝ) : ℂ) - 1) + E₂ μ)
    (hD_cont : ContinuousOn D (Set.Icc c 1)) (hD : ∀ μ ∈ Set.Icc c 1, ‖D μ‖ ≤ Bd)
    (hE₂_cont : ContinuousOn E₂ (Set.Ioi (1 : ℝ)))
    (hE₂ : ∀ μ ∈ Set.Ioi (1 : ℝ), ‖E₂ μ‖ ≤ C₂ * μ ^ ((n : ℝ) - 3)) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ,
      ‖ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I)‖ ≤ C * (1 + |y|) ^ κ :=
  spectral_zeta_polynomial_growth n hn δ hδ0 hδ1 hμ hmono hA hWeyl ζ Z Z₀ Z₁ H hζ hH_holo
    hH_eq h₁ hZ₁_holo hZ₁_eq h₁_bound hZ_split hc0 hc1 hBd hC₂ D E₂ hZ₀_rep hD_split hD_cont hD
    hE₂_cont hE₂ (shellBound_of_weyl n μ)

/-- **原题形式的最终版本**：`ζ(Δ_g; n/2-δ+iy) = O(|y|^κ)`（`|y| → ∞`），
壳层界由 Weyl 计数上界提供。这就是题目 9 的形式化答案。 -/
theorem spectral_zeta_isBigO_of_weyl
    (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {μ : ℕ → ℝ} (hμ : ∀ j, 0 < μ j) (hmono : Monotone μ)
    {A : ℝ} (hA : 0 < A)
    (hWeyl : ∀ (N : ℕ) (x : ℝ), 0 < x →
      ((Finset.range N).filter (fun j => μ j ≤ x)).card ≤ A * (1 + x) ^ (n : ℝ))
    (ζ Z Z₀ Z₁ H : ℂ → ℂ)
    (hζ : ∀ s : ℂ, ζ s = Z (2 * s))
    (hH_holo : AnalyticOnNhd ℂ H {z : ℂ | (n : ℝ) - 2 < z.re})
    (hH_eq : ∀ z : ℂ, (n : ℝ) - 2 < z.re → z ≠ (n : ℂ) → H z = (z - (n : ℂ)) * Z z)
    (h₁ : ℂ → ℝ → ℂ)
    (hZ₁_holo : Differentiable ℂ Z₁)
    (hZ₁_eq : ∀ z : ℂ, Z₁ z = ∑' j, h₁ z (μ j))
    (h₁_bound : ∀ t : ℝ, t < (n : ℝ) → ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, ∀ j : ℕ,
      ‖h₁ ((t : ℝ) + (v : ℂ) * Complex.I) (μ j)‖ ≤
        C * (μ j)⁻¹ ^ (n : ℝ) * (Real.sqrt (1 + v ^ 2)) ^ ((n : ℝ) - t) *
          (1 + |Real.log (Real.sqrt (1 + v ^ 2)) - Real.log (μ j)|)⁻¹ ^ 2)
    (hZ_split : ∀ z : ℂ, (n : ℝ) < z.re → Z z = Z₀ z + Z₁ z)
    {c A₀ Nc Bd C₂ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hBd : 0 ≤ Bd) (hC₂ : 0 ≤ C₂)
    (D E₂ : ℝ → ℂ)
    (hZ₀_rep : ∀ z : ℂ, (n : ℝ) < z.re → Z₀ z = (c : ℂ) ^ (-z) * (Nc : ℂ) +
        (∫ μ in c..1, (μ : ℂ) ^ (-z) * D μ) +
        (∫ μ in Set.Ioi (1 : ℝ), (μ : ℂ) ^ (-z) * D μ))
    (hD_split : ∀ μ ∈ Set.Ioi (1 : ℝ),
      D μ = (A₀ : ℂ) * (μ : ℂ) ^ (((n : ℝ) : ℂ) - 1) + E₂ μ)
    (hD_cont : ContinuousOn D (Set.Icc c 1)) (hD : ∀ μ ∈ Set.Icc c 1, ‖D μ‖ ≤ Bd)
    (hE₂_cont : ContinuousOn E₂ (Set.Ioi (1 : ℝ)))
    (hE₂ : ∀ μ ∈ Set.Ioi (1 : ℝ), ‖E₂ μ‖ ≤ C₂ * μ ^ ((n : ℝ) - 3)) :
    ∃ κ : ℝ, 0 < κ ∧
      (fun y : ℝ => ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I))
        =O[Filter.cocompact ℝ] (fun y : ℝ => (|y| : ℝ) ^ κ) :=
  spectral_zeta_isBigO n hn δ hδ0 hδ1 hμ hmono hA hWeyl ζ Z Z₀ Z₁ H hζ hH_holo hH_eq h₁ hZ₁_holo
    hZ₁_eq h₁_bound hZ_split hc0 hc1 hBd hC₂ D E₂ hZ₀_rep hD_split hD_cont hD hE₂_cont hE₂
    (shellBound_of_weyl n μ)

#print axioms Z₀cleared_differentiable
#print axioms Z_eq_Z₀A6_add_Z₁
#print axioms spectral_zeta_polynomial_growth
#print axioms spectral_zeta_isBigO
#print axioms spectral_zeta_growth_of_weyl
#print axioms spectral_zeta_isBigO_of_weyl

end SpectralZetaComplete
