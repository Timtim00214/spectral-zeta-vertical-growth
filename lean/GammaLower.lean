import Mathlib

open scoped Real ComplexConjugate
open Complex MeasureTheory Set

/-! # A vertical lower bound for Gamma from the reflection and beta identities -/

private theorem gamma_half_lower (w : ℂ) (hw : w.re = 1 / 2) :
    Real.sqrt π * Real.exp (-π * |w.im| / 2) ≤ ‖Complex.Gamma w‖ := by
  have hconj : 1 - w = conj w := by
    apply Complex.ext <;> simp [hw] <;> norm_num
  have harg : (π : ℂ) * w = (π : ℂ) / 2 + ((π * w.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hw] <;> ring
  have hsin : Complex.sin ((π : ℂ) * w) = (Real.cosh (π * w.im) : ℂ) := by
    rw [harg, add_comm, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  have href := Complex.Gamma_mul_Gamma_one_sub w
  rw [hconj, Complex.Gamma_conj, hsin] at href
  have hsq : ‖Complex.Gamma w‖ ^ 2 = π / Real.cosh (π * w.im) := by
    simpa only [pow_two, norm_mul, norm_div, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos (Real.cosh_pos _)] using congrArg norm href
  have hcosh : Real.cosh (π * w.im) ≤ Real.exp (π * |w.im|) := by
    rw [Real.cosh_eq]
    have hp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self w.im) Real.pi_pos.le)
    have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs w.im) Real.pi_pos.le)
    rw [mul_neg] at hm
    linarith
  have hsqLower : (Real.sqrt π * Real.exp (-π * |w.im| / 2)) ^ 2 ≤ ‖Complex.Gamma w‖ ^ 2 := by
    rw [hsq, mul_pow, Real.sq_sqrt Real.pi_pos.le, pow_two, ← Real.exp_add]
    rw [show -π * |w.im| / 2 + -π * |w.im| / 2 = -(π * |w.im|) by ring, Real.exp_neg,
      ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (Real.cosh_pos _) hcosh
  nlinarith [norm_nonneg (Complex.Gamma w), Real.sqrt_nonneg π,
    Real.exp_pos (-π * |w.im| / 2), mul_nonneg (Real.sqrt_nonneg π)
      (Real.exp_pos (-π * |w.im| / 2)).le]

private theorem norm_beta_le (w : ℂ) (d : ℝ) :
    ‖Complex.betaIntegral w d‖ ≤ ‖Complex.betaIntegral (w.re : ℂ) d‖ := by
  let f : ℝ → ℝ := fun x => x ^ (w.re - 1) * (1 - x) ^ (d - 1)
  have hnorm : ∫ x in (0 : ℝ)..1, ‖(x : ℂ) ^ (w - 1) * (1 - (x : ℂ)) ^ ((d : ℂ) - 1)‖ =
      ∫ x in (0 : ℝ)..1, f x := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    have hx' : 0 < 1 - x := sub_pos.mpr hx.2
    change ‖(x : ℂ) ^ (w - 1) * (1 - (x : ℂ)) ^ ((d : ℂ) - 1)‖ = f x
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
      show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hx']
    simp [f]
  have hreal : Complex.betaIntegral (w.re : ℂ) d = ((∫ x in (0 : ℝ)..1, f x : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro x hx
    have hx' : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
    simp only [f, Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le, Complex.ofReal_cpow hx',
      Complex.ofReal_sub, Complex.ofReal_one]
  calc
    ‖Complex.betaIntegral w d‖ ≤ ∫ x in (0 : ℝ)..1,
        ‖(x : ℂ) ^ (w - 1) * (1 - (x : ℂ)) ^ ((d : ℂ) - 1)‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ = ∫ x in (0 : ℝ)..1, f x := hnorm
    _ ≤ ‖Complex.betaIntegral (w.re : ℂ) d‖ := by rw [hreal, Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _

private theorem gamma_vertical_lower_of_half_le (σ : ℝ) (hσ : 1 / 2 ≤ σ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s.re = σ → c * Real.exp (-π * |s.im| / 2) ≤ ‖Complex.Gamma s‖ := by
  rcases hσ.eq_or_lt with hσ | hσ
  · exact ⟨Real.sqrt π, Real.sqrt_pos.2 Real.pi_pos, fun s hs => gamma_half_lower s (hs.trans hσ.symm)⟩
  let d := σ - 1 / 2
  have hd : 0 < d := sub_pos.mpr hσ
  let B := ‖Complex.betaIntegral (1 / 2) d‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hG : 0 < ‖Complex.Gamma (d : ℂ)‖ := norm_pos_iff.mpr
    (Complex.Gamma_ne_zero_of_re_pos (by simpa using hd))
  refine ⟨Real.sqrt π * ‖Complex.Gamma (d : ℂ)‖ / B, by positivity, ?_⟩
  intro s hs
  let w := s - (d : ℂ)
  have hw : w.re = 1 / 2 := by simp [w, d, hs]
  have hwi : w.im = s.im := by simp [w]
  have hws : w + (d : ℂ) = s := sub_add_cancel _ _
  have hb : ‖Complex.betaIntegral w d‖ ≤ B := by
    have F := norm_beta_le w d
    rw [hw] at F
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at F
    exact F.trans (le_add_of_nonneg_right zero_le_one)
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := w) (t := (d : ℂ))
    (by rw [hw]; norm_num) (by simpa using hd)
  have hprod : ‖Complex.Gamma w‖ * ‖Complex.Gamma (d : ℂ)‖ =
      ‖Complex.Gamma s‖ * ‖Complex.betaIntegral w d‖ := by
    simpa only [norm_mul, hws] using congrArg norm h
  have hwlower := gamma_half_lower w hw
  rw [hwi] at hwlower
  calc
    Real.sqrt π * ‖Complex.Gamma (d : ℂ)‖ / B * Real.exp (-π * |s.im| / 2) =
        (Real.sqrt π * Real.exp (-π * |s.im| / 2) * ‖Complex.Gamma (d : ℂ)‖) / B := by ring
    _ ≤ ‖Complex.Gamma s‖ := (div_le_iff₀ hB).2 <| calc
      _ ≤ ‖Complex.Gamma w‖ * ‖Complex.Gamma (d : ℂ)‖ := mul_le_mul_of_nonneg_right hwlower hG.le
      _ = ‖Complex.Gamma s‖ * ‖Complex.betaIntegral w d‖ := hprod
      _ ≤ ‖Complex.Gamma s‖ * B := mul_le_mul_of_nonneg_left hb (norm_nonneg _)

/-- For each fixed real part above `-1/2`, Gamma admits an exponential lower bound
with a loss of at most one power of the imaginary part. -/
theorem gamma_vertical_lower (σ : ℝ) (hσ : -(1 / 2 : ℝ) < σ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s.re = σ → 1 ≤ |s.im| →
      c * Real.exp (-π * |s.im| / 2) / |s.im| ≤ ‖Complex.Gamma s‖ := by
  by_cases h : 1 / 2 ≤ σ
  · obtain ⟨c, hc, H⟩ := gamma_vertical_lower_of_half_le σ h
    exact ⟨c, hc, fun s hs ht => (div_le_self (by positivity) ht).trans (H s hs)⟩
  have hσ' : 1 / 2 ≤ σ + 1 := by linarith
  obtain ⟨c, hc, H⟩ := gamma_vertical_lower_of_half_le (σ + 1) hσ'
  have hC : 0 < (|σ| + 1) := by positivity
  refine ⟨c / (|σ| + 1), by positivity, ?_⟩
  intro s hs ht
  have hs0 : s ≠ 0 := by intro hh; norm_num [hh] at ht
  have hsNorm : ‖s‖ ≤ (|σ| + 1) * |s.im| := by
    calc
      ‖s‖ = ‖(s.re : ℂ) + (s.im : ℂ) * I‖ := congrArg norm (Complex.re_add_im s).symm
      _ ≤ ‖(s.re : ℂ)‖ + ‖(s.im : ℂ) * I‖ := norm_add_le _ _
      _ = |σ| + |s.im| := by simp [Complex.norm_real, Real.norm_eq_abs, hs]
      _ ≤ (|σ| + 1) * |s.im| := by nlinarith [mul_nonneg (abs_nonneg σ) (sub_nonneg.mpr ht)]
  have hlower := H (s + 1) (by simp [hs])
  rw [Complex.add_im, Complex.one_im, add_zero, Complex.Gamma_add_one _ hs0, norm_mul] at hlower
  have ht0 : 0 < |s.im| := lt_of_lt_of_le zero_lt_one ht
  rw [div_mul_eq_mul_div, div_div]
  rw [div_le_iff₀ (mul_pos hC ht0)]
  exact hlower.trans (by simpa only [mul_comm] using
    mul_le_mul_of_nonneg_right hsNorm (norm_nonneg (Complex.Gamma s)))
