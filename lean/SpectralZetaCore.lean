import Mathlib

open Complex Real MeasureTheory Set Filter Asymptotics
open scoped Topology

set_option maxHeartbeats 800000

namespace SpectralZetaCore

/-!
# 题目 9 的形式化解答：解析核心

本文件把论文（`papers/zeta-growth-en.tex`）路线 A 中**除两条文献输入以外**的
解析步骤形式化：

1. `Z₁_vertical_bound`：由 LPS Lemma 7.1.5 的核点态估计与 Weyl 计数上界，
   推出振荡部分 `Z₁` 的竖直线界 `‖Z₁(t+iv)‖ ≤ B₁⟨v⟩^{n-t}`
   （即 LPS Corollary 7.2.1 的证明，以及论文 (A.2)）。
2. `compactPart_differentiable` / `tailPart_differentiable`：磨光部分两段积分的
   全纯性（Mellin 变换的微分定理）。
3. `integral_Ioi_one_cpow`：复幂在 `(1,∞)` 上的积分 `∫₁^∞ μ^w dμ = -1/(w+1)`。
4. `Z₀_eq_A6`：论文 (A.6)——把磨光部分写成
   `Z₀(z) = c^{-z}N₀(c) + ∫_c^1 μ^{-z}D(μ)dμ + A₀/(z-n) + ∫_1^∞ μ^{-z}E₂(μ)dμ`
   （对 `Re z > n`，再由 `SpectralZetaComplete` 用恒等定理延拓到 `Re z > n-2`）。

文献输入（作为假设）：LPS Lemma 7.1.5 的核点态估计、Li–Strohmaier (1.18) 的
磨光密度展开 `D = A₀μ^{n-1} + E₂`。
-/

/-! ### 1. 振荡部分 `Z₁`：由核点态估计与 Weyl 界推出竖直线界 -/

/-- 壳层求和输入：由 `ShellSum.shell_sum_uniform` 提供（Weyl 计数上界下的
对数权求和，常数与 `L` 无关）。 -/
def ShellBound (n : ℕ) (μ : ℕ → ℝ) : Prop :=
  ∀ (hμ : ∀ j, 0 < μ j) (hmono : Monotone μ) {A : ℝ} (hA : 0 < A)
    (hWeyl : ∀ (N : ℕ) (x : ℝ), 0 < x →
      ((Finset.range N).filter (fun j => μ j ≤ x)).card ≤ A * (1 + x) ^ (n : ℝ)),
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ,
      Summable (fun j : ℕ => (μ j)⁻¹ ^ (n : ℝ) * (1 + |L - Real.log (μ j)|)⁻¹ ^ 2) ∧
        (∑' j : ℕ, (μ j)⁻¹ ^ (n : ℝ) * (1 + |L - Real.log (μ j)|)⁻¹ ^ 2) ≤ C

/-- **LPS Corollary 7.2.1 / 论文 (A.2)。** 设 `Z₁(z) = Σ_j h₁(z,μ_j)`，且核满足
LPS Lemma 7.1.5 的点态估计（取 `κ = n-t`、`r = 2`）：
`|h₁(t+iv,μ)| ≤ C μ^{-n} ⟨v⟩^{n-t} (1 + |ln⟨v⟩ - ln μ|)^{-2}`。
则在 Weyl 计数上界下 `‖Z₁(t+iv)‖ ≤ B₁⟨v⟩^{n-t}`。 -/
theorem Z₁_vertical_bound (n : ℕ) {μ : ℕ → ℝ}
    (hShell : ShellBound n μ)
    (hμ : ∀ j, 0 < μ j) (hmono : Monotone μ) {A : ℝ} (hA : 0 < A)
    (hWeyl : ∀ (N : ℕ) (x : ℝ), 0 < x →
      ((Finset.range N).filter (fun j => μ j ≤ x)).card ≤ A * (1 + x) ^ (n : ℝ))
    (Z₁ : ℂ → ℂ) (h₁ : ℂ → ℝ → ℂ)
    (hZ₁_eq : ∀ z : ℂ, Z₁ z = ∑' j, h₁ z (μ j))
    (t : ℝ)
    (h₁_bound : ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, ∀ j : ℕ,
      ‖h₁ ((t : ℝ) + (v : ℂ) * Complex.I) (μ j)‖ ≤
        C * (μ j)⁻¹ ^ (n : ℝ) * (Real.sqrt (1 + v ^ 2)) ^ ((n : ℝ) - t) *
          (1 + |Real.log (Real.sqrt (1 + v ^ 2)) - Real.log (μ j)|)⁻¹ ^ 2) :
    ∃ B₁ : ℝ, 0 < B₁ ∧ ∀ v : ℝ,
      ‖Z₁ ((t : ℝ) + (v : ℂ) * Complex.I)‖ ≤ B₁ * (1 + v ^ 2) ^ (((n : ℝ) - t) / 2) := by
  obtain ⟨C, hC, hb⟩ := h₁_bound
  obtain ⟨Cs, hCs, hsh⟩ := hShell hμ hmono hA hWeyl
  refine ⟨C * Cs, mul_pos hC hCs, fun v => ?_⟩
  let z : ℂ := (t : ℝ) + (v : ℂ) * Complex.I
  let L : ℝ := Real.log (Real.sqrt (1 + v ^ 2))
  obtain ⟨hsum, htsum⟩ := hsh L
  have hsqrt_pos : 0 < Real.sqrt (1 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hterm : ∀ j : ℕ, ‖h₁ z (μ j)‖ ≤
      (C * (Real.sqrt (1 + v ^ 2)) ^ ((n : ℝ) - t)) *
        ((μ j)⁻¹ ^ (n : ℝ) * (1 + |L - Real.log (μ j)|)⁻¹ ^ 2) := by
    intro j
    have h := hb v j
    have hrew : C * (μ j)⁻¹ ^ (n : ℝ) * (Real.sqrt (1 + v ^ 2)) ^ ((n : ℝ) - t) *
        (1 + |Real.log (Real.sqrt (1 + v ^ 2)) - Real.log (μ j)|)⁻¹ ^ 2 =
        (C * (Real.sqrt (1 + v ^ 2)) ^ ((n : ℝ) - t)) *
          ((μ j)⁻¹ ^ (n : ℝ) * (1 + |L - Real.log (μ j)|)⁻¹ ^ 2) := by
      dsimp [L, z]; ring
    linarith
  have hsum_norm : Summable (fun j : ℕ => ‖h₁ z (μ j)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hsum.mul_left _)
  calc ‖Z₁ z‖
      = ‖∑' j, h₁ z (μ j)‖ := by rw [hZ₁_eq z]
    _ ≤ ∑' j, ‖h₁ z (μ j)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' j, (C * (Real.sqrt (1 + v ^ 2)) ^ ((n : ℝ) - t)) *
          ((μ j)⁻¹ ^ (n : ℝ) * (1 + |L - Real.log (μ j)|)⁻¹ ^ 2) :=
        hsum_norm.tsum_le_tsum hterm (hsum.mul_left _)
    _ = (C * (Real.sqrt (1 + v ^ 2)) ^ ((n : ℝ) - t)) *
          ∑' j, (μ j)⁻¹ ^ (n : ℝ) * (1 + |L - Real.log (μ j)|)⁻¹ ^ 2 := by
        rw [tsum_mul_left]
    _ ≤ (C * (Real.sqrt (1 + v ^ 2)) ^ ((n : ℝ) - t)) * Cs :=
        mul_le_mul_of_nonneg_left htsum
          (mul_pos hC (Real.rpow_pos_of_pos hsqrt_pos _)).le
    _ = (C * Cs) * (1 + v ^ 2) ^ (((n : ℝ) - t) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        have hexp : (1 / (2 : ℝ)) * ((n : ℝ) - t) = ((n : ℝ) - t) / 2 := by ring
        rw [hexp]
        ring

/-! ### 2. 磨光部分的两段积分：Mellin 表示与全纯性 -/

/-- 紧区间项 `∫_c^1 μ^{-z} D(μ) dμ`，写成 Mellin 变换。 -/
noncomputable def compactPart (c : ℝ) (D : ℝ → ℂ) (z : ℂ) : ℂ :=
  mellin ((Set.Ioc c 1).indicator D) (1 - z)

/-- 尾项 `∫_1^∞ μ^{-z} E₂(μ) dμ`，写成 Mellin 变换。 -/
noncomputable def tailPart (E₂ : ℝ → ℂ) (z : ℂ) : ℂ :=
  mellin ((Set.Ioi (1 : ℝ)).indicator E₂) (1 - z)

theorem compactPart_eq (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (D : ℝ → ℂ) (z : ℂ) :
    compactPart c D z = ∫ μ in c..1, (μ : ℂ) ^ (-z) * D μ := by
  unfold compactPart mellin
  have hsub : (1 - z) - 1 = -z := by ring
  rw [hsub, ← indicator_smul]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hc0)),
    intervalIntegral.integral_of_le hc1]
  rfl

theorem tailPart_eq (E₂ : ℝ → ℂ) (z : ℂ) :
    tailPart E₂ z = ∫ μ in Set.Ioi (1 : ℝ), (μ : ℂ) ^ (-z) * E₂ μ := by
  unfold tailPart mellin
  have hsub : (1 - z) - 1 = -z := by ring
  rw [hsub, ← indicator_smul]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]
  rfl

private lemma cutoff_locallyIntegrable {S : Set ℝ} {f : ℝ → ℂ} {C p : ℝ}
    (hS : MeasurableSet S) (hf : AEStronglyMeasurable f (volume.restrict S))
    (hbound : ∀ r ∈ S, ‖f r‖ ≤ C * r ^ p) :
    LocallyIntegrableOn (S.indicator f) (Ioi (0 : ℝ)) := by
  have hpow : ContinuousOn (fun r : ℝ => C * r ^ p) (Ioi 0) := by
    refine continuousOn_const.mul (continuousOn_of_forall_continuousAt fun r hr => ?_)
    exact Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hr))
  apply (hpow.locallyIntegrableOn measurableSet_Ioi).mono
    ((aestronglyMeasurable_indicator_iff hS).mpr hf)
  filter_upwards [] with r
  by_cases hr : r ∈ S
  · rw [indicator_of_mem hr]
    exact (hbound r hr).trans (le_abs_self _)
  · rw [indicator_of_notMem hr, norm_zero]
    exact norm_nonneg _

/-- 紧区间项关于 `z` 全纯（对所有 `z ∈ ℂ`）。 -/
theorem compactPart_differentiable {c Bd : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (D : ℝ → ℂ) (hD_cont : ContinuousOn D (Set.Icc c 1))
    (hD : ∀ μ ∈ Set.Icc c 1, ‖D μ‖ ≤ Bd) (z : ℂ) :
    DifferentiableAt ℂ (compactPart c D) z := by
  have hloc : LocallyIntegrableOn ((Set.Ioc c 1).indicator D) (Set.Ioi 0) := by
    refine cutoff_locallyIntegrable (C := Bd) (p := (0 : ℝ)) measurableSet_Ioc ?_ ?_
    · exact ((hD_cont.mono Set.Ioc_subset_Icc_self).aemeasurable
        measurableSet_Ioc).aestronglyMeasurable
    · intro r hr
      have h := hD r ⟨hr.1.le, hr.2⟩
      simpa using h
  have htop : (Set.Ioc c 1).indicator D =ᶠ[atTop] 0 :=
    (eventually_gt_atTop (1 : ℝ)).mono fun r hr =>
      Set.indicator_of_notMem (fun h : r ∈ Set.Ioc c 1 => (not_le_of_gt hr) h.2) _
  have hbot : (Set.Ioc c 1).indicator D =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
    have h : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), r < c := Iio_mem_nhds hc0
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun r hr =>
      Set.indicator_of_notMem (fun h : r ∈ Set.Ioc c 1 => (not_lt_of_ge hr.le) h.1) _
  have hdiff : DifferentiableAt ℂ (mellin ((Set.Ioc c 1).indicator D)) (1 - z) := by
    refine mellin_differentiableAt_of_isBigO_rpow
      (a := (1 - z).re + 1) (b := (1 - z).re - 1) hloc ?_ ?_ ?_ ?_
    · exact (isBigO_zero _ _).congr' htop.symm EventuallyEq.rfl
    · simp
    · exact (isBigO_zero _ _).congr' hbot.symm EventuallyEq.rfl
    · simp
  exact hdiff.comp z ((differentiableAt_const 1).sub differentiableAt_id)

/-- 尾项关于 `z` 在 `Re z > n - 2` 上全纯。 -/
theorem tailPart_differentiable (n : ℕ) {C₂ : ℝ} (E₂ : ℝ → ℂ)
    (hE₂_cont : ContinuousOn E₂ (Set.Ioi (1 : ℝ)))
    (hE₂ : ∀ μ ∈ Set.Ioi (1 : ℝ), ‖E₂ μ‖ ≤ C₂ * μ ^ ((n : ℝ) - 3))
    (z : ℂ) (hz : (n : ℝ) - 2 < z.re) :
    DifferentiableAt ℂ (tailPart E₂) z := by
  have hloc : LocallyIntegrableOn ((Set.Ioi (1 : ℝ)).indicator E₂) (Set.Ioi 0) := by
    refine cutoff_locallyIntegrable (C := C₂) (p := (n : ℝ) - 3) measurableSet_Ioi ?_ ?_
    · exact (hE₂_cont.aemeasurable measurableSet_Ioi).aestronglyMeasurable
    · intro r hr
      exact hE₂ r hr
  have htop : (Set.Ioi (1 : ℝ)).indicator E₂ =O[atTop] (fun t : ℝ => t ^ (-(3 - (n : ℝ)))) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C₂, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    rw [Set.indicator_of_mem ht, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    have h := hE₂ t ht
    have hexp : (n : ℝ) - 3 = -(3 - (n : ℝ)) := by ring
    rw [hexp] at h
    exact h
  have hbot : (Set.Ioi (1 : ℝ)).indicator E₂ =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
    have h : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), r < 1 := Iio_mem_nhds zero_lt_one
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun r hr =>
      Set.indicator_of_notMem (not_lt_of_ge hr.le) _
  have hdiff : DifferentiableAt ℂ (mellin ((Set.Ioi (1 : ℝ)).indicator E₂)) (1 - z) := by
    refine mellin_differentiableAt_of_isBigO_rpow
      (a := 3 - (n : ℝ)) (b := (1 - z).re - 1) hloc htop ?_ ?_ ?_
    · simp; linarith
    · exact (isBigO_zero _ _).congr' hbot.symm EventuallyEq.rfl
    · simp
  exact hdiff.comp z ((differentiableAt_const 1).sub differentiableAt_id)

/-! ### 3. 复幂在 `(1,∞)` 上的积分 -/

/-- `Re w < -1` 时 `∫_1^∞ μ^w dμ = -1/(w+1)`。 -/
theorem integral_Ioi_one_cpow {w : ℂ} (hw : w.re < -1) :
    ∫ μ in Set.Ioi (1 : ℝ), (μ : ℂ) ^ w = -1 / (w + 1) := by
  have hw1 : w + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hw' : w ≠ -1 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hderiv : ∀ μ ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun y : ℝ => (y : ℂ) ^ (w + 1) / (w + 1)) ((μ : ℂ) ^ w) μ := by
    intro μ hμ
    have hμ0 : μ ≠ 0 := by linarith [Set.mem_Ici.mp hμ]
    exact hasDerivAt_ofReal_cpow_const' hμ0 hw'
  have hint : IntegrableOn (fun μ : ℝ => (μ : ℂ) ^ w) (Set.Ioi (1 : ℝ)) := by
    have hg : IntegrableOn (fun μ : ℝ => μ ^ w.re) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt hw zero_lt_one
    refine hg.mono' ?_ ?_
    · have hcont : ContinuousOn (fun μ : ℝ => (μ : ℂ) ^ w) (Set.Ioi 0) := by
        refine continuousOn_of_forall_continuousAt fun μ hμ => ?_
        exact Complex.continuousAt_ofReal_cpow_const μ w (Or.inr (ne_of_gt hμ))
      exact ((hcont.mono (Set.Ioi_subset_Ioi zero_le_one)).aemeasurable
        measurableSet_Ioi).aestronglyMeasurable
    · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with μ hμ
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hμ)]
  have htend : Filter.Tendsto (fun y : ℝ => (y : ℂ) ^ (w + 1) / (w + 1))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpos : 0 < -(w.re + 1) := by linarith
    have h2 : Filter.Tendsto (fun y : ℝ => y ^ (w.re + 1)) Filter.atTop (nhds 0) := by
      have h3 := tendsto_rpow_neg_atTop hpos
      refine h3.congr fun y => ?_
      congr 1; ring
    have h1 : Filter.Tendsto (fun y : ℝ => y ^ (w.re + 1) / ‖w + 1‖) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using h2.mul_const (‖w + 1‖⁻¹)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp [Complex.add_re]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [h]
  simp [Complex.one_cpow]
  ring

/-! ### 4. 论文 (A.6)：磨光部分的显式表达式 -/

/-- 论文 (A.6) 的右端（对 `z ≠ n` 有定义）。 -/
noncomputable def Z₀A6 (n : ℕ) (c A₀ Nc : ℝ) (D E₂ : ℝ → ℂ) (z : ℂ) : ℂ :=
  (c : ℂ) ^ (-z) * (Nc : ℂ) + compactPart c D z + (A₀ : ℂ) / (z - (n : ℂ)) + tailPart E₂ z

/-- **论文 (A.6)。** 对 `Re z > n`，若磨光部分满足 Mellin 表示
`Z₀(z) = c^{-z}N₀(c) + ∫_c^1 μ^{-z}D(μ)dμ + ∫_1^∞ μ^{-z}D(μ)dμ`，
且 `D(μ) = A₀μ^{n-1} + E₂(μ)`（`μ ≥ 1`），则 `Z₀(z)` 等于 `Z₀A6`。 -/
theorem Z₀_eq_A6 (n : ℕ) {c A₀ Nc C₂ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (D E₂ : ℝ → ℂ) (Z₀ : ℂ → ℂ)
    (hZ₀_rep : ∀ z : ℂ, (n : ℝ) < z.re →
      Z₀ z = (c : ℂ) ^ (-z) * (Nc : ℂ) +
        (∫ μ in c..1, (μ : ℂ) ^ (-z) * D μ) +
        (∫ μ in Set.Ioi (1 : ℝ), (μ : ℂ) ^ (-z) * D μ))
    (hD_split : ∀ μ ∈ Set.Ioi (1 : ℝ),
      D μ = (A₀ : ℂ) * (μ : ℂ) ^ (((n : ℝ) : ℂ) - 1) + E₂ μ)
    (hE₂ : ∀ μ ∈ Set.Ioi (1 : ℝ), ‖E₂ μ‖ ≤ C₂ * μ ^ ((n : ℝ) - 3))
    (hE₂_cont : ContinuousOn E₂ (Set.Ioi (1 : ℝ)))
    (z : ℂ) (hz : (n : ℝ) < z.re) :
    Z₀ z = Z₀A6 n c A₀ Nc D E₂ z := by
  have hz0 : z ≠ (n : ℂ) := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have htail_int : IntegrableOn (fun μ : ℝ => (μ : ℂ) ^ (-z) * E₂ μ) (Set.Ioi (1 : ℝ)) := by
    have hg : IntegrableOn (fun μ : ℝ => C₂ * μ ^ ((n : ℝ) - 3 - z.re)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : (n : ℝ) - 3 - z.re < -1)
        zero_lt_one).const_mul C₂
    refine hg.mono' ?_ ?_
    · have hcont : ContinuousOn (fun μ : ℝ => (μ : ℂ) ^ (-z) * E₂ μ) (Set.Ioi (1 : ℝ)) := by
        refine (continuousOn_of_forall_continuousAt fun μ hμ => ?_).mul hE₂_cont
        exact Complex.continuousAt_ofReal_cpow_const μ (-z)
          (Or.inr (ne_of_gt (zero_lt_one.trans hμ)))
      exact (hcont.aemeasurable measurableSet_Ioi).aestronglyMeasurable
    · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with μ hμ
      have hμ0 : 0 < μ := zero_lt_one.trans hμ
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hμ0]
      have hre : (-z).re = -z.re := by simp
      rw [hre]
      have h := hE₂ μ hμ
      have h1 : μ ^ (-z.re) * ‖E₂ μ‖ ≤ μ ^ (-z.re) * (C₂ * μ ^ ((n : ℝ) - 3)) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hμ0.le _)
      have h2 : μ ^ (-z.re) * (C₂ * μ ^ ((n : ℝ) - 3)) = C₂ * μ ^ ((n : ℝ) - 3 - z.re) := by
        calc μ ^ (-z.re) * (C₂ * μ ^ ((n : ℝ) - 3))
            = C₂ * (μ ^ (-z.re) * μ ^ ((n : ℝ) - 3)) := by ring
          _ = C₂ * μ ^ ((n : ℝ) - 3 - z.re) := by
              rw [← Real.rpow_add hμ0]
              congr 1; ring
      linarith
  have hA₀_int : IntegrableOn
      (fun μ : ℝ => (μ : ℂ) ^ (-z) * ((A₀ : ℂ) * (μ : ℂ) ^ (((n : ℝ) : ℂ) - 1)))
      (Set.Ioi (1 : ℝ)) := by
    have hg : IntegrableOn (fun μ : ℝ => ‖A₀‖ * μ ^ ((n : ℝ) - 1 - z.re))
        (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : (n : ℝ) - 1 - z.re < -1)
        zero_lt_one).const_mul ‖A₀‖
    refine hg.mono' ?_ ?_
    · have hcont : ContinuousOn
          (fun μ : ℝ => (μ : ℂ) ^ (-z) * ((A₀ : ℂ) * (μ : ℂ) ^ (((n : ℝ) : ℂ) - 1)))
          (Set.Ioi (1 : ℝ)) := by
        refine (continuousOn_of_forall_continuousAt fun μ hμ => ?_).mul
          (continuousOn_const.mul (continuousOn_of_forall_continuousAt fun μ hμ => ?_))
        · exact Complex.continuousAt_ofReal_cpow_const μ (-z)
            (Or.inr (ne_of_gt (zero_lt_one.trans hμ)))
        · exact Complex.continuousAt_ofReal_cpow_const μ (((n : ℝ) : ℂ) - 1)
            (Or.inr (ne_of_gt (zero_lt_one.trans hμ)))
      exact (hcont.aemeasurable measurableSet_Ioi).aestronglyMeasurable
    · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with μ hμ
      have hμ0 : 0 < μ := zero_lt_one.trans hμ
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hμ0,
        Complex.norm_cpow_eq_rpow_re_of_pos hμ0]
      have hA₀n : ‖(A₀ : ℂ)‖ = ‖A₀‖ := by rw [Complex.norm_real]
      rw [hA₀n]
      have hre : (-z).re = -z.re := by simp
      have hre2 : (((n : ℝ) : ℂ) - 1).re = (n : ℝ) - 1 := by simp
      rw [hre, hre2]
      have h2 : μ ^ (-z.re) * (‖A₀‖ * μ ^ ((n : ℝ) - 1)) =
          ‖A₀‖ * μ ^ ((n : ℝ) - 1 - z.re) := by
        calc μ ^ (-z.re) * (‖A₀‖ * μ ^ ((n : ℝ) - 1))
            = ‖A₀‖ * (μ ^ (-z.re) * μ ^ ((n : ℝ) - 1)) := by ring
          _ = ‖A₀‖ * μ ^ ((n : ℝ) - 1 - z.re) := by
              rw [← Real.rpow_add hμ0]
              congr 1; ring
      exact h2.le
  -- 主计算
  rw [hZ₀_rep z hz]
  unfold Z₀A6
  rw [compactPart_eq c hc0.le hc1 D z, tailPart_eq E₂ z]
  have hsplit : (∫ μ in Set.Ioi (1 : ℝ), (μ : ℂ) ^ (-z) * D μ) =
      (∫ μ in Set.Ioi (1 : ℝ),
        (μ : ℂ) ^ (-z) * ((A₀ : ℂ) * (μ : ℂ) ^ (((n : ℝ) : ℂ) - 1))) +
      (∫ μ in Set.Ioi (1 : ℝ), (μ : ℂ) ^ (-z) * E₂ μ) := by
    have hcongr : (∫ μ in Set.Ioi (1 : ℝ), (μ : ℂ) ^ (-z) * D μ) =
        ∫ μ in Set.Ioi (1 : ℝ),
          ((μ : ℂ) ^ (-z) * ((A₀ : ℂ) * (μ : ℂ) ^ (((n : ℝ) : ℂ) - 1)) +
            (μ : ℂ) ^ (-z) * E₂ μ) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      rw [hD_split μ hμ, mul_add]
    rw [hcongr]
    exact MeasureTheory.integral_add hA₀_int htail_int
  rw [hsplit]
  have hA₀ : (∫ μ in Set.Ioi (1 : ℝ),
      (μ : ℂ) ^ (-z) * ((A₀ : ℂ) * (μ : ℂ) ^ (((n : ℝ) : ℂ) - 1))) =
      (A₀ : ℂ) / (z - (n : ℂ)) := by
    have h1 : (∫ μ in Set.Ioi (1 : ℝ),
        (μ : ℂ) ^ (-z) * ((A₀ : ℂ) * (μ : ℂ) ^ (((n : ℝ) : ℂ) - 1))) =
        (A₀ : ℂ) * ∫ μ in Set.Ioi (1 : ℝ), (μ : ℂ) ^ (((n : ℝ) : ℂ) - 1 - z) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (μ : ℂ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (zero_lt_one.trans hμ))
      have hcp : (μ : ℂ) ^ (-z) * (μ : ℂ) ^ (((n : ℝ) : ℂ) - 1) =
          (μ : ℂ) ^ (((n : ℝ) : ℂ) - 1 - z) := by
        rw [← Complex.cpow_add _ _ hμ0]
        congr 1; ring
      calc (μ : ℂ) ^ (-z) * ((A₀ : ℂ) * (μ : ℂ) ^ (((n : ℝ) : ℂ) - 1))
          = (A₀ : ℂ) * ((μ : ℂ) ^ (-z) * (μ : ℂ) ^ (((n : ℝ) : ℂ) - 1)) := by ring
        _ = (A₀ : ℂ) * (μ : ℂ) ^ (((n : ℝ) : ℂ) - 1 - z) := by rw [hcp]
    rw [h1]
    have hw : (((n : ℝ) : ℂ) - 1 - z).re < -1 := by simp; linarith
    have h2 : (∫ μ in Set.Ioi (1 : ℝ), (μ : ℂ) ^ (((n : ℝ) : ℂ) - 1 - z)) =
        -1 / (((n : ℝ) : ℂ) - 1 - z + 1) := integral_Ioi_one_cpow hw
    rw [h2]
    have h3 : (((n : ℝ) : ℂ) - 1 - z + 1 : ℂ) = -((z : ℂ) - (n : ℂ)) := by
      push_cast; ring
    rw [h3]
    field_simp [sub_ne_zero.mpr hz0]
  rw [hA₀]
  ring

#print axioms Z₁_vertical_bound
#print axioms compactPart_differentiable
#print axioms tailPart_differentiable
#print axioms integral_Ioi_one_cpow
#print axioms Z₀_eq_A6

end SpectralZetaCore
