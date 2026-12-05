import ZetaGrowth
import GammaLower
import MellinContinuation

namespace ZetaGrowth

open MeasureTheory

set_option maxHeartbeats 500000 in
/-- Growth from split heat data, a fixed-angle identity in the convergent region,
and the holomorphic zeta factor with its leading pole cleared. -/
theorem growth_from_fixed_angle_seed (n : ℕ) (hn : 1 ≤ n)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (D : SplitRayData ((n : ℝ) / 2)) (ζ Z : ℂ → ℂ)
    (hK : ContinuousOn D.K {z : ℂ | 0 < z.re})
    (hRapid : ∀ θ : ℝ, -(Real.pi / 2) < θ → θ < Real.pi / 2 →
      ∀ a : ℝ, ∃ C : ℝ, ∀ r ∈ Set.Ioi (1 : ℝ),
        ‖D.K ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - (D.h : ℂ)‖ ≤ C * r ^ (-a))
    (hZ : AnalyticOnNhd ℂ Z {s : ℂ | (n : ℝ) / 2 - 1 < s.re})
    (hZ_eq : ∀ s : ℂ, (n : ℝ) / 2 - 1 < s.re → s ≠ (((n : ℝ) / 2) : ℂ) →
      Z s = (s - (((n : ℝ) / 2) : ℂ)) * ζ s)
    (hseed : ∀ θ : ℝ, -(Real.pi / 2) < θ → θ < Real.pi / 2 →
      ∀ s : ℂ, (n : ℝ) / 2 < s.re →
        Complex.Gamma s * ζ s =
          Complex.exp ((θ : ℂ) * s * Complex.I) *
          (D.near θ s + D.far θ s +
            ((D.a0 : ℂ) * Complex.exp (((-((n : ℝ) / 2 * θ) : ℝ) : ℂ) * Complex.I)) /
              (s - (((n : ℝ) / 2) : ℂ)) + (-(D.h : ℂ)) / s)) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 3 ≤ |y| →
      ‖ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I)‖ ≤ C * |y| ^ κ := by
  let α : ℝ := (n : ℝ) / 2
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hσ : -(1 / 2 : ℝ) < α - δ := by dsimp [α]; linarith
  obtain ⟨cΓ, hcΓ, hΓ⟩ := gamma_vertical_lower (α - δ) hσ
  refine growth_from_split_heat n hn δ (p := -1) (by norm_num) hδ hδ1 D ζ ?_ cΓ hcΓ ?_
  · intro s hsre hsim
    let θ := theta s.im
    have hθ := theta_mem_Ioo s.im hsim
    let ray (r : ℝ) := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let A : ℂ := (D.a0 : ℂ) * Complex.exp (((-(α * θ) : ℝ) : ℂ) * Complex.I)
    let f (r : ℝ) := D.K (ray r) - A * (r : ℂ) ^ ((-α : ℝ) : ℂ)
    let g (r : ℝ) := D.K (ray r) - (D.h : ℂ)
    have hray : Continuous ray := Complex.continuous_ofReal.mul continuous_const
    have hKr : ContinuousOn (fun r => D.K (ray r)) (Set.Ioi 0) := by
      refine hK.comp hray.continuousOn ?_
      intro r hr
      have hc := Real.cos_pos_of_mem_Ioo hθ
      have hr' : 0 < r := hr
      change 0 < (ray r).re
      simpa [ray, Complex.mul_re, Complex.exp_re, Complex.mul_im] using mul_pos hr' hc
    have hf : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 1)) := by
      have hf' : ContinuousOn f (Set.Ioi 0) := by
        refine hKr.sub (continuousOn_const.mul ?_)
        apply continuousOn_of_forall_continuousAt
        intro r hr
        exact Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt (Set.mem_Ioi.mp hr)))
      exact ((hf'.mono Set.Ioc_subset_Ioi_self).aemeasurable measurableSet_Ioc).aestronglyMeasurable
    have hg : AEStronglyMeasurable g (volume.restrict (Set.Ioi 1)) :=
      (((hKr.sub continuousOn_const).mono (Set.Ioi_subset_Ioi zero_le_one)).aemeasurable
        measurableSet_Ioi).aestronglyMeasurable
    have hs : α - 1 < s.re := by change s.re = α - δ at hsre; linarith
    have hsα : s ≠ (α : ℂ) := by
      intro he; rw [he, Complex.ofReal_im, abs_zero] at hsim; norm_num at hsim
    have hs₀ : s ≠ 0 := by
      intro he; rw [he, Complex.zero_im, abs_zero] at hsim; norm_num at hsim
    have hNear : ∃ C : ℝ, ∀ r ∈ Set.Ioc (0 : ℝ) 1, ‖f r‖ ≤ C * r ^ (1 - α) :=
      ⟨D.C * Real.cos θ ^ (-D.M), fun r hr => D.hHeat θ r hθ.1 hθ.2 hr.1 hr.2⟩
    have hreg (z : ℂ) : MellinContinuation.regularized α θ A (-(D.h : ℂ)) f g z =
        Complex.exp ((θ : ℂ) * z * Complex.I) *
          (D.near θ z + D.far θ z + A / (z - (α : ℂ)) + (-(D.h : ℂ)) / z) := by
      rw [MellinContinuation.regularized, MellinContinuation.near_eq_intervalIntegral,
        MellinContinuation.far_eq_setIntegral]
      rfl
    have hαcast : (α : ℂ) = (n : ℂ) / 2 := by
      dsimp [α]
      push_cast
      norm_num
    have heq := MellinContinuation.continue_gamma_zeta (ζ := ζ) hα hf hg hNear
      (hRapid θ hθ.1 hθ.2) hZ (fun z hz hnz => by
        rw [hαcast] at hnz ⊢
        exact hZ_eq z hz hnz) (fun z hz => by
        rw [max_eq_left hα] at hz
        rw [hreg, hαcast]
        exact hseed θ hθ.1 hθ.2 z hz) hs hsα hs₀
    rw [hreg] at heq
    rw [heq, hαcast]
    push_cast
    have hphase : (θ : ℂ) * (s - (n : ℂ) / 2) * Complex.I =
        ((-(α * θ) : ℝ) : ℂ) * Complex.I + (θ : ℂ) * s * Complex.I := by
      dsimp [α]
      push_cast
      ring
    change _ = Complex.exp ((θ : ℂ) * s * Complex.I) * (D.near θ s + D.far θ s) + _
    rw [hphase, Complex.exp_add]
    dsimp only [A]
    simp only [div_eq_mul_inv]
    ring
  · intro s hsre hs3
    have hs1 : 1 ≤ |s.im| := by linarith
    simpa only [div_eq_mul_inv, Real.rpow_neg (abs_nonneg s.im), Real.rpow_one] using hΓ s hsre hs1

#print axioms growth_from_fixed_angle_seed
end ZetaGrowth
