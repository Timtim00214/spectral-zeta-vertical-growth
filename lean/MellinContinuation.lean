import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

open Set Filter Asymptotics MeasureTheory Complex
open scoped Topology

noncomputable section

namespace MellinContinuation

/-- The near-ray integral, with its heat terms already subtracted. -/
def near (f : ℝ → ℂ) : ℂ → ℂ := mellin ((Ioc (0 : ℝ) 1).indicator f)

/-- The far-ray integral. -/
def far (f : ℝ → ℂ) : ℂ → ℂ := mellin ((Ioi (1 : ℝ)).indicator f)

private theorem near_eq_zero_atTop (f : ℝ → ℂ) :
    (Ioc (0 : ℝ) 1).indicator f =ᶠ[atTop] 0 :=
  (eventually_gt_atTop (1 : ℝ)).mono fun r hr =>
    indicator_of_notMem (fun h : r ∈ Ioc (0 : ℝ) 1 => (not_le_of_gt hr) h.2) _

private theorem far_eq_zero_atZero (f : ℝ → ℂ) :
    (Ioi (1 : ℝ)).indicator f =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
  have h : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), r < 1 := Iio_mem_nhds zero_lt_one
  exact (h.filter_mono nhdsWithin_le_nhds).mono fun r hr =>
    indicator_of_notMem (not_lt_of_ge hr.le) _

/-- The small-radius Mellin integral is holomorphic for `α - 1 < Re s`. -/
theorem near_differentiableOn {α : ℝ} {f : ℝ → ℂ}
    (hloc : LocallyIntegrableOn ((Ioc (0 : ℝ) 1).indicator f) (Ioi 0))
    (hzero : (Ioc (0 : ℝ) 1).indicator f =O[𝓝[>] 0] (fun r => r ^ (1 - α))) :
    DifferentiableOn ℂ (near f) {s : ℂ | α - 1 < s.re} := by
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  refine mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := α - 1) hloc
    ((isBigO_zero _ _).congr' (near_eq_zero_atTop f).symm EventuallyEq.rfl)
    (lt_add_one _) ?_ hs
  simpa only [neg_sub] using hzero

/-- A far-ray term decreasing faster than every inverse power has an entire Mellin transform. -/
theorem far_differentiable {f : ℝ → ℂ}
    (hloc : LocallyIntegrableOn ((Ioi (1 : ℝ)).indicator f) (Ioi 0))
    (htop : ∀ a : ℝ, (Ioi (1 : ℝ)).indicator f =O[atTop] (fun r => r ^ (-a))) :
    Differentiable ℂ (far f) := by
  intro s
  exact mellin_differentiableAt_of_isBigO_rpow hloc (htop (s.re + 1)) (lt_add_one _)
    ((isBigO_zero _ _).congr' (far_eq_zero_atZero f).symm EventuallyEq.rfl)
    (sub_one_lt s.re)

/-- The rotated Mellin expression at one fixed angle. The residues `A` and `B`
include any constant angle factors associated with the two subtracted terms. -/
def regularized (α θ : ℝ) (A B : ℂ) (f g : ℝ → ℂ) (s : ℂ) : ℂ :=
  exp ((θ : ℂ) * s * I) * (near f s + far g s + A / (s - α) + B / s)

/-- Continue a fixed-angle Mellin identity on the whole half-plane away from the
possibly singular points `0` and `α`. `H` is the holomorphic extension of the
pole-cleared function and can take nonzero values at the cleared poles. -/
theorem continue_regularized {α θ : ℝ} {A B : ℂ} {f g : ℝ → ℂ} {G H : ℂ → ℂ}
    (hf : LocallyIntegrableOn ((Ioc (0 : ℝ) 1).indicator f) (Ioi 0))
    (hf₀ : (Ioc (0 : ℝ) 1).indicator f =O[𝓝[>] 0] (fun r => r ^ (1 - α)))
    (hg : LocallyIntegrableOn ((Ioi (1 : ℝ)).indicator g) (Ioi 0))
    (hgTop : ∀ a : ℝ, (Ioi (1 : ℝ)).indicator g =O[atTop] (fun r => r ^ (-a)))
    (hH : AnalyticOnNhd ℂ H {s : ℂ | α - 1 < s.re})
    (hH_eq : ∀ s : ℂ, α - 1 < s.re → s ≠ (α : ℂ) → s ≠ 0 →
      H s = (s - (α : ℂ)) * s * G s)
    (hseed : ∀ s : ℂ, max α 0 < s.re → G s = regularized α θ A B f g s)
    {s : ℂ} (hs : α - 1 < s.re) (hsα : s ≠ (α : ℂ)) (hs₀ : s ≠ 0) :
    G s = regularized α θ A B f g s := by
  let U : Set ℂ := {z | α - 1 < z.re}
  let Q : ℂ → ℂ := fun z => exp ((θ : ℂ) * z * I) *
    ((z - (α : ℂ)) * z * (near f z + far g z) + z * A + (z - (α : ℂ)) * B)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hQ : AnalyticOnNhd ℂ Q U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    dsimp only [Q]
    have hConst (c : ℂ) : DifferentiableOn ℂ (fun _ : ℂ => c) U := differentiableOn_const c
    have hId : DifferentiableOn ℂ (fun z : ℂ => z) U := differentiableOn_id
    have hSub := hId.sub (hConst (α : ℂ))
    have hParts := (near_differentiableOn hf hf₀).add (far_differentiable hg hgTop).differentiableOn
    exact ((((hConst (θ : ℂ)).mul hId).mul (hConst I)).cexp).mul
      ((((hSub.mul hId).mul hParts).add (hId.mul (hConst A))).add (hSub.mul (hConst B)))
  have hclear (z : ℂ) (hzα : z ≠ (α : ℂ)) (hz₀ : z ≠ 0) :
      (z - (α : ℂ)) * z * regularized α θ A B f g z = Q z := by
    unfold regularized Q
    field_simp [sub_ne_zero.mpr hzα, hz₀]
  let z₀ : ℂ := ((max α 0 + 1 : ℝ) : ℂ)
  have hz₀ : max α 0 < z₀.re := by simp [z₀]
  have hα : α ≤ max α 0 := le_max_left ..
  have h0 : 0 ≤ max α 0 := le_max_right ..
  have hz₀U : z₀ ∈ U := by show α - 1 < z₀.re; linarith
  have hsmall : ∀ᶠ z in 𝓝 z₀, max α 0 < z.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds hz₀
  have hev : H =ᶠ[𝓝 z₀] Q := by
    filter_upwards [hsmall] with z hz
    have hzU : α - 1 < z.re := by linarith
    have hzα : z ≠ (α : ℂ) := by intro h; simp [h] at hz
    have hz₀' : z ≠ 0 := by intro h; simp [h] at hz
    rw [hH_eq z hzU hzα hz₀', hseed z hz, hclear z hzα hz₀']
  have heq := hH.eqOn_of_preconnected_of_eventuallyEq hQ
    (convex_halfSpace_re_gt (α - 1)).isPreconnected hz₀U hev hs
  rw [hH_eq s hs hsα hs₀, ← hclear s hsα hs₀] at heq
  exact mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr hsα) hs₀) heq

/-- The near transform is the usual interval integral over `(0, 1]`. -/
theorem near_eq_intervalIntegral (f : ℝ → ℂ) (s : ℂ) :
    near f s = ∫ r in (0 : ℝ)..1, (r : ℂ) ^ (s - 1) * f r := by
  unfold near mellin
  rw [← indicator_smul]
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr Ioc_subset_Ioi_self, intervalIntegral.integral_of_le zero_le_one]
  rfl

/-- The far transform is the set integral over `(1, ∞)`. -/
theorem far_eq_setIntegral (f : ℝ → ℂ) (s : ℂ) :
    far f s = ∫ r in Ioi (1 : ℝ), (r : ℂ) ^ (s - 1) * f r := by
  unfold far mellin
  rw [← indicator_smul]
  rw [setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]
  rfl

private theorem cutoff_locallyIntegrable {S : Set ℝ} {f : ℝ → ℂ} {C p : ℝ}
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

/-- Continue the fixed-angle formula from measurable ray data and pointwise heat
bounds. Measurability is required only on the integration intervals. -/
theorem continue_regularized_of_bounds {α θ : ℝ} {A B : ℂ} {f g : ℝ → ℂ} {G H : ℂ → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 1)))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 1)))
    (hNear : ∃ C : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ‖f r‖ ≤ C * r ^ (1 - α))
    (hFar : ∀ a : ℝ, ∃ C : ℝ, ∀ r ∈ Ioi (1 : ℝ), ‖g r‖ ≤ C * r ^ (-a))
    (hH : AnalyticOnNhd ℂ H {s : ℂ | α - 1 < s.re})
    (hH_eq : ∀ s : ℂ, α - 1 < s.re → s ≠ (α : ℂ) → s ≠ 0 →
      H s = (s - (α : ℂ)) * s * G s)
    (hseed : ∀ s : ℂ, max α 0 < s.re → G s = regularized α θ A B f g s)
    {s : ℂ} (hs : α - 1 < s.re) (hsα : s ≠ (α : ℂ)) (hs₀ : s ≠ 0) :
    G s = regularized α θ A B f g s := by
  obtain ⟨C, hC⟩ := hNear
  obtain ⟨D, hD⟩ := hFar 0
  refine continue_regularized (cutoff_locallyIntegrable measurableSet_Ioc hf hC) ?_
    (cutoff_locallyIntegrable measurableSet_Ioi hg hD) ?_ hH hH_eq hseed hs hsα hs₀
  · refine isBigO_iff.mpr ⟨C, ?_⟩
    have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    have hlt : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hpos, hlt] with r hr hlt
    have hmem : r ∈ Ioc (0 : ℝ) 1 := ⟨hr, hlt.le⟩
    rw [indicator_of_mem hmem, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
    exact hC r hmem
  · intro a
    obtain ⟨D, hD⟩ := hFar a
    refine isBigO_iff.mpr ⟨D, (eventually_gt_atTop (1 : ℝ)).mono fun r hr => ?_⟩
    rw [indicator_of_mem hr, Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hr).le _)]
    exact hD r hr

/-- For nonnegative `α`, the shifted Gamma function absorbs the possible pole
at zero. The remaining analytic input is a holomorphic extension `Z` of the
zeta factor with its pole at `α` cleared. -/
theorem continue_gamma_zeta {α θ : ℝ} {A B : ℂ} {f g : ℝ → ℂ} {ζ Z : ℂ → ℂ}
    (hα : 0 ≤ α)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 1)))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 1)))
    (hNear : ∃ C : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ‖f r‖ ≤ C * r ^ (1 - α))
    (hFar : ∀ a : ℝ, ∃ C : ℝ, ∀ r ∈ Ioi (1 : ℝ), ‖g r‖ ≤ C * r ^ (-a))
    (hZ : AnalyticOnNhd ℂ Z {s : ℂ | α - 1 < s.re})
    (hZ_eq : ∀ s : ℂ, α - 1 < s.re → s ≠ (α : ℂ) → Z s = (s - (α : ℂ)) * ζ s)
    (hseed : ∀ s : ℂ, max α 0 < s.re → Gamma s * ζ s = regularized α θ A B f g s)
    {s : ℂ} (hs : α - 1 < s.re) (hsα : s ≠ (α : ℂ)) (hs₀ : s ≠ 0) :
    Gamma s * ζ s = regularized α θ A B f g s := by
  refine continue_regularized_of_bounds (H := fun z => Gamma (z + 1) * Z z)
    hf hg hNear hFar ?_ ?_ hseed hs hsα hs₀
  · refine AnalyticOnNhd.mul ?_ hZ
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const continuous_re)
    intro z hz
    have hz' : α - 1 < z.re := hz
    have hGamma : DifferentiableAt ℂ Gamma (z + 1) := by
      apply differentiableAt_Gamma
      intro n hn
      have hre := congrArg Complex.re hn
      simp only [add_re, one_re, neg_re, natCast_re] at hre
      have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    exact (hGamma.comp z (differentiableAt_id.add_const 1)).differentiableWithinAt
  · intro z hz hzα hz₀
    rw [Gamma_add_one z hz₀, hZ_eq z hz hzα]
    ac_rfl

end MellinContinuation
