import Mathlib

open Complex Real

namespace ZetaGrowth

/-!
# Polynomial growth of the spectral zeta function on vertical lines

This file formalizes the analytic core of the following theorem.

Let `M` be a closed Riemannian manifold of dimension `n`, let `Δ_g` be its Laplacian
and `ζ(Δ_g; s) = ∑ λ_j^{-s}` its spectral zeta function.  Put `σ = n/2 − δ` with
`δ ∈ (0,1)`.  Then there is `κ > 0` such that

`|ζ(Δ_g; σ + i y)| ≤ C · |y|^κ`   for `|y| ≥ 3`.

## The argument

Write `Φ(s) = Γ(s) ζ(s)` and `K₊(t) = Tr e^{−tΔ} − dim ker Δ`. The accompanying
proof in ANSWER.md shows `K₊(t) = a₀ t^{−n/2} − dim ker Δ + R(t)`, with
`|R(r e^{iθ})| ≤ C (cos θ)^{−M} r^{1−n/2}` for `0 < r ≤ 1` and `|θ| < π/2`.

On the rotated ray, subtract these two terms only in the small-radius Mellin integral.
They give the fractions with `β₀ = n/2` and `β_n = 0`. The remaining near and far
integrals are `A` and `B`. The finite sum uses `Finset.range N`, so for this
application take `N = n + 1` and assign zero to the other coefficients.

For `θ = sign(y) (π/2 − ε)` and `ε = (log|y|)/|y|`, every term carries the factor
`exp(−(π/2 − ε)|y|)`. Combining it with the reciprocal Gamma bound leaves `|y|`.

The rotated Mellin formula, its integral estimates, and Stirling's lower bound
are hypotheses of `SpectralZeta`.
-/

/-- The exponent `β_j = (n − j)/2` of the `j`-th heat-kernel term. -/
noncomputable def beta (n j : ℕ) : ℝ := ((n : ℝ) - (j : ℝ)) / 2

/-- The rotation angle: `π/2 − ε` with `ε = log|y|/|y|`, signed according to `y`. -/
noncomputable def theta (y : ℝ) : ℝ :=
  (Real.pi / 2 - Real.log |y| / |y|) * (if 0 ≤ y then 1 else -1)

/-! ### Elementary estimates for the rotation angle -/

lemma theta_mul_y (y : ℝ) :
    -theta y * y = -(Real.pi / 2 - Real.log |y| / |y|) * |y| := by
  unfold theta
  rcases le_or_gt 0 y with h | h
  · rw [ite_eq_left h, abs_of_nonneg h]; ring
  · rw [ite_eq_right (not_le.mpr h), abs_of_neg h]; ring

lemma cos_theta (y : ℝ) : Real.cos (theta y) = Real.sin (Real.log |y| / |y|) := by
  unfold theta
  rcases le_or_gt 0 y with h | h
  · have h1 : (Real.pi / 2 - Real.log |y| / |y|) * (if 0 ≤ y then 1 else -1) =
        Real.pi / 2 - Real.log |y| / |y| := by simp [h]
    rw [h1, Real.cos_pi_div_two_sub]
  · have h1 : (Real.pi / 2 - Real.log |y| / |y|) * (if 0 ≤ y then 1 else -1) =
        -(Real.pi / 2 - Real.log |y| / |y|) := by simp [not_le.mpr h]
    rw [h1, Real.cos_neg, Real.cos_pi_div_two_sub]

lemma eps_le_one (y : ℝ) (hy : 1 ≤ |y|) : Real.log |y| / |y| ≤ 1 := by
  have h1 : Real.log |y| ≤ |y| - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h2 : 0 < |y| := by linarith
  rw [div_le_one h2]
  linarith

lemma one_le_log (y : ℝ) (hy : 3 ≤ |y|) : 1 ≤ Real.log |y| := by
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
  have h : Real.log 3 ≤ Real.log |y| := Real.log_le_log (by norm_num) hy
  linarith

lemma exp_eps_mul (y : ℝ) (hy : 1 ≤ |y|) :
    Real.exp (Real.log |y| / |y| * |y|) = |y| := by
  have h2 : 0 < |y| := by linarith
  rw [div_mul_cancel₀ _ h2.ne', Real.exp_log h2]

lemma sin_eps_ge (y : ℝ) (hy : 1 ≤ |y|) :
    2 / Real.pi * (Real.log |y| / |y|) ≤ Real.sin (Real.log |y| / |y|) := by
  refine Real.mul_le_sin ?_ ?_
  · exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  · calc Real.log |y| / |y| ≤ 1 := eps_le_one y hy
      _ ≤ Real.pi / 2 := by linarith [Real.two_le_pi]

/-- The exponential factor of the rotated contour cancels the one from `1/Γ`. -/
lemma exp_theta_cancel (y : ℝ) (hy : 1 ≤ |y|) :
    Real.exp (-theta y * y) * Real.exp (Real.pi * |y| / 2) = |y| := by
  rw [theta_mul_y, ← Real.exp_add]
  have h1 : -(Real.pi / 2 - Real.log |y| / |y|) * |y| + Real.pi * |y| / 2 =
      Real.log |y| / |y| * |y| := by ring
  rw [h1, exp_eps_mul y hy]

/-! ### Real powers -/

lemma rpow_le_rpow_of_exponent_nonpos {x y z : ℝ} (hy : 0 < y) (hxy : y ≤ x) (hz : z ≤ 0) :
    x ^ z ≤ y ^ z := by
  have hx : 0 < x := by linarith
  have h1 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx.le
  have h2 : x⁻¹ ≤ y⁻¹ := inv_anti₀ hy hxy
  calc x ^ z = (x⁻¹) ^ (-z) := by rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv]
    _ ≤ (y⁻¹) ^ (-z) := Real.rpow_le_rpow h1 h2 (by linarith)
    _ = y ^ z := by rw [Real.inv_rpow hy.le, Real.rpow_neg hy.le, inv_inv]

/-- The sector factor `(cos θ)^{−M}` is at most `(π/2)^M |y|^M`. -/
lemma cos_theta_rpow_neg (y M : ℝ) (hy : 3 ≤ |y|) (hM : 0 ≤ M) :
    (Real.cos (theta y)) ^ (-M) ≤ (Real.pi / 2) ^ M * |y| ^ M := by
  have hypos : 0 < |y| := by linarith
  have hlog1 : 1 ≤ Real.log |y| := one_le_log y hy
  have hlogpos : 0 < Real.log |y| := by linarith
  have hcos : 2 / Real.pi * (Real.log |y| / |y|) ≤ Real.cos (theta y) := by
    rw [cos_theta]; exact sin_eps_ge y (by linarith)
  have hbase : 0 < 2 / Real.pi * (Real.log |y| / |y|) := by positivity
  have h1 : (Real.cos (theta y)) ^ (-M) ≤
      (2 / Real.pi * (Real.log |y| / |y|)) ^ (-M) :=
    rpow_le_rpow_of_exponent_nonpos hbase hcos (by linarith)
  have h2 : (2 / Real.pi * (Real.log |y| / |y|)) ^ (-M) =
      (Real.pi / 2) ^ M * (|y| / Real.log |y|) ^ M := by
    rw [Real.mul_rpow (by positivity) (by positivity),
        Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
        ← Real.inv_rpow (by positivity), ← Real.inv_rpow (by positivity),
        inv_div, inv_div]
  have h3 : |y| / Real.log |y| ≤ |y| := by
    rw [div_le_iff₀ hlogpos]; nlinarith
  calc (Real.cos (theta y)) ^ (-M)
      ≤ (2 / Real.pi * (Real.log |y| / |y|)) ^ (-M) := h1
    _ = (Real.pi / 2) ^ M * (|y| / Real.log |y|) ^ M := h2
    _ ≤ (Real.pi / 2) ^ M * |y| ^ M :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h3 hM) (by positivity)

/-! ### Complex exponentials on the rotated ray -/

lemma norm_exp_mul_I (θ : ℝ) (s : ℂ) :
    ‖Complex.exp ((θ : ℂ) * s * Complex.I)‖ = Real.exp (-θ * s.im) := by
  have h : ((θ : ℂ) * s * Complex.I).re = -θ * s.im := by
    simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [Complex.norm_exp, h]

lemma norm_exp_sub_mul_I (θ β : ℝ) (s : ℂ) :
    ‖Complex.exp ((θ : ℂ) * (s - (β : ℂ)) * Complex.I)‖ = Real.exp (-θ * s.im) := by
  rw [norm_exp_mul_I]
  simp

lemma abs_im_le_norm_sub (s : ℂ) (β : ℝ) : |s.im| ≤ ‖s - (β : ℂ)‖ := by
  have h : (s - (β : ℂ)).im = s.im := by simp
  rw [← h]
  exact Complex.abs_im_le_norm _

/-- 当 `|y| ≥ 3` 时旋转角严格落在 `(-π/2, π/2)` 内。 -/
lemma theta_mem_Ioo (y : ℝ) (hy : 3 ≤ |y|) :
    -(Real.pi / 2) < theta y ∧ theta y < Real.pi / 2 := by
  have hy1 : 1 ≤ |y| := by linarith
  have hlog0 : 0 < Real.log |y| := lt_of_lt_of_le zero_lt_one (one_le_log y hy)
  have heps0 : 0 < Real.log |y| / |y| := div_pos hlog0 (by linarith)
  have heps1 : Real.log |y| / |y| ≤ 1 := eps_le_one y hy1
  have hpi : (1 : ℝ) < Real.pi := by have h := Real.two_le_pi; linarith
  rcases le_or_gt 0 y with h | h
  · have ht : theta y = Real.pi / 2 - Real.log |y| / |y| := by
      simp [theta, h]
    rw [ht]
    constructor <;> linarith
  · have ht : theta y = -(Real.pi / 2 - Real.log |y| / |y|) := by
      simp [theta, h]
    rw [ht]
    constructor <;> linarith

/-! ### The packaged geometric input -/

/-- The data of the spectral zeta function of a closed Riemannian `n`-manifold on the
line `Re s = n/2 − δ`, together with the estimates coming from the heat-kernel
asymptotic expansion in a sector and from Stirling's formula.

* `ζ` is the spectral zeta function and `Φ s = Γ(s) ζ(s)`.
* `A s` is the near part `∫_0^1 r^{s−1} R(r e^{iθ}) dr` of the rotated Mellin
  integral, and `B s` is the far part `∫_1^∞ r^{s−1} K₊(r e^{iθ}) dr`.
* `M` and `M₂` are the powers of `1 / cos θ` bounding the near and far parts.
* `hΓ` is Stirling's bound `|Γ(σ+iy)| ≥ cΓ e^{−π|y|/2} |y|^{σ−1/2}`. -/
structure SpectralZeta (n : ℕ) (δ : ℝ) (p : ℝ := (n : ℝ) / 2 - δ - 1 / 2) where
  ζ : ℂ → ℂ
  Φ : ℂ → ℂ
  A : ℂ → ℂ
  B : ℂ → ℂ
  N : ℕ
  a : ℕ → ℝ
  M : ℝ
  M₂ : ℝ
  C : ℝ
  hC : 0 < C
  hM : 0 ≤ M
  hM₂ : 0 ≤ M₂
  hΦ : ∀ s : ℂ, s.re = (n : ℝ) / 2 - δ → 3 ≤ |s.im| → Φ s = Complex.Gamma s * ζ s
  hrep : ∀ s : ℂ, s.re = (n : ℝ) / 2 - δ → 3 ≤ |s.im| →
    Φ s = Complex.exp ((theta s.im : ℂ) * s * Complex.I) * (A s + B s) +
      ∑ j ∈ Finset.range N, (a j : ℂ) *
        Complex.exp ((theta s.im : ℂ) * (s - (beta n j : ℂ)) * Complex.I) /
        (s - (beta n j : ℂ))
  hA : ∀ s : ℂ, s.re = (n : ℝ) / 2 - δ → 3 ≤ |s.im| →
    ‖A s‖ ≤ C * (Real.cos (theta s.im)) ^ (-M)
  hB : ∀ s : ℂ, s.re = (n : ℝ) / 2 - δ → 3 ≤ |s.im| →
    ‖B s‖ ≤ C * (Real.cos (theta s.im)) ^ (-M₂)
  ha : ∀ j : ℕ, |a j| ≤ C
  cΓ : ℝ
  hcΓ : 0 < cΓ
  hΓ : ∀ s : ℂ, s.re = (n : ℝ) / 2 - δ → 3 ≤ |s.im| →
    cΓ * Real.exp (-Real.pi * |s.im| / 2) * |s.im| ^ p ≤
      ‖Complex.Gamma s‖

/-! ### Bounding `Φ` on the rotated contour -/

lemma norm_Phi_le (n : ℕ) (δ : ℝ) {p : ℝ} (Z : SpectralZeta n δ p) (s : ℂ)
    (hsre : s.re = (n : ℝ) / 2 - δ) (hsim : 3 ≤ |s.im|) :
    ‖Z.Φ s‖ ≤ Real.exp (-theta s.im * s.im) * Z.C *
      ((Real.cos (theta s.im)) ^ (-Z.M) +
        (Real.cos (theta s.im)) ^ (-Z.M₂) + (Z.N : ℝ) / |s.im|) := by
  have hpos : 0 < |s.im| := by linarith
  have hsum : ‖∑ j ∈ Finset.range Z.N, (Z.a j : ℂ) *
        Complex.exp ((theta s.im : ℂ) * (s - (beta n j : ℂ)) * Complex.I) /
        (s - (beta n j : ℂ))‖ ≤
      (Z.N : ℝ) * (Z.C * Real.exp (-theta s.im * s.im) / |s.im|) := by
    calc ‖∑ j ∈ Finset.range Z.N, (Z.a j : ℂ) *
            Complex.exp ((theta s.im : ℂ) * (s - (beta n j : ℂ)) * Complex.I) /
            (s - (beta n j : ℂ))‖
        ≤ ∑ j ∈ Finset.range Z.N, ‖(Z.a j : ℂ) *
            Complex.exp ((theta s.im : ℂ) * (s - (beta n j : ℂ)) * Complex.I) /
            (s - (beta n j : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range Z.N, Z.C * Real.exp (-theta s.im * s.im) / |s.im| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_div, norm_mul, Complex.norm_real, norm_exp_sub_mul_I]
          have h1 : |Z.a j| * Real.exp (-theta s.im * s.im) ≤
              Z.C * Real.exp (-theta s.im * s.im) :=
            mul_le_mul_of_nonneg_right (Z.ha j) (Real.exp_pos _).le
          have h2 : |s.im| ≤ ‖s - (beta n j : ℂ)‖ := abs_im_le_norm_sub s (beta n j)
          have hne : s - (beta n j : ℂ) ≠ 0 := by
            intro h
            have h0 : (s - (beta n j : ℂ)).im = 0 := by rw [h]; simp
            have h1' : (s - (beta n j : ℂ)).im = s.im := by simp
            rw [h1'] at h0
            rw [h0, abs_zero] at hpos
            exact lt_irrefl 0 hpos
          calc |Z.a j| * Real.exp (-theta s.im * s.im) / ‖s - (beta n j : ℂ)‖
              ≤ Z.C * Real.exp (-theta s.im * s.im) / ‖s - (beta n j : ℂ)‖ :=
                div_le_div_of_nonneg_right h1 (norm_nonneg _)
            _ ≤ Z.C * Real.exp (-theta s.im * s.im) / |s.im| := by
                rw [div_le_div_iff₀ (norm_pos_iff.mpr hne) hpos]
                exact mul_le_mul_of_nonneg_left h2
                  (mul_nonneg Z.hC.le (Real.exp_pos _).le)
      _ = (Z.N : ℝ) * (Z.C * Real.exp (-theta s.im * s.im) / |s.im|) := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hAB : ‖Z.A s + Z.B s‖ ≤
      Z.C * (Real.cos (theta s.im)) ^ (-Z.M) +
      Z.C * (Real.cos (theta s.im)) ^ (-Z.M₂) := by
    calc ‖Z.A s + Z.B s‖ ≤ ‖Z.A s‖ + ‖Z.B s‖ := norm_add_le _ _
      _ ≤ Z.C * (Real.cos (theta s.im)) ^ (-Z.M) +
          Z.C * (Real.cos (theta s.im)) ^ (-Z.M₂) :=
        add_le_add (Z.hA s hsre hsim) (Z.hB s hsre hsim)
  rw [Z.hrep s hsre hsim]
  calc ‖Complex.exp ((theta s.im : ℂ) * s * Complex.I) * (Z.A s + Z.B s) +
          ∑ j ∈ Finset.range Z.N, (Z.a j : ℂ) *
            Complex.exp ((theta s.im : ℂ) * (s - (beta n j : ℂ)) * Complex.I) /
            (s - (beta n j : ℂ))‖
      ≤ ‖Complex.exp ((theta s.im : ℂ) * s * Complex.I) * (Z.A s + Z.B s)‖ +
          ‖∑ j ∈ Finset.range Z.N, (Z.a j : ℂ) *
            Complex.exp ((theta s.im : ℂ) * (s - (beta n j : ℂ)) * Complex.I) /
            (s - (beta n j : ℂ))‖ := norm_add_le _ _
    _ ≤ Real.exp (-theta s.im * s.im) * ‖Z.A s + Z.B s‖ +
          (Z.N : ℝ) * (Z.C * Real.exp (-theta s.im * s.im) / |s.im|) := by
        rw [norm_mul, norm_exp_mul_I]
        exact add_le_add (le_refl _) hsum
    _ ≤ Real.exp (-theta s.im * s.im) *
          (Z.C * (Real.cos (theta s.im)) ^ (-Z.M) +
            Z.C * (Real.cos (theta s.im)) ^ (-Z.M₂)) +
          (Z.N : ℝ) * (Z.C * Real.exp (-theta s.im * s.im) / |s.im|) :=
        add_le_add (mul_le_mul_of_nonneg_left hAB (Real.exp_pos _).le) (le_refl _)
    _ = Real.exp (-theta s.im * s.im) * Z.C *
          ((Real.cos (theta s.im)) ^ (-Z.M) +
            (Real.cos (theta s.im)) ^ (-Z.M₂) + (Z.N : ℝ) / |s.im|) := by
        ring

/-! ### The main estimate -/

/-- **Polynomial growth on the line `Re s = n/2 − δ`.**  For every `δ ∈ (0,1)` there are
`κ > 0` and `C' > 0` such that `|ζ(Δ_g; n/2 − δ + i y)| ≤ C' |y|^κ` for `|y| ≥ 3`.
One can take `κ = 3 + M + M₂`, where `M` (resp. `M₂`) is the exponent in the sector-uniform
heat-kernel remainder estimate for the near part (resp. the far part) of the rotated contour
integral; both are exponents of `1/cos θ`. -/
private theorem growth_with_gamma_power (n : ℕ) (δ : ℝ) {p : ℝ} (hp : -2 ≤ p)
    (Z : SpectralZeta n δ p) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C' : ℝ, 0 < C' ∧ ∀ y : ℝ, 3 ≤ |y| →
      ‖Z.ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I)‖ ≤ C' * |y| ^ κ := by
  set σ : ℝ := (n : ℝ) / 2 - δ
  set K : ℝ := (Real.pi / 2) ^ Z.M + (Real.pi / 2) ^ Z.M₂ + (Z.N : ℝ)
  have hK : 0 < K := by
    have h1 : 0 < (Real.pi / 2) ^ Z.M := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < (Real.pi / 2) ^ Z.M₂ := Real.rpow_pos_of_pos (by positivity) _
    have h3 : 0 ≤ (Z.N : ℝ) := Nat.cast_nonneg _
    linarith
  have hRatio : 0 < Z.C / Z.cΓ := div_pos Z.hC Z.hcΓ
  refine ⟨3 + Z.M + Z.M₂, by linarith [Z.hM, Z.hM₂], Z.C / Z.cΓ * K,
    mul_pos hRatio hK, ?_⟩
  intro y hy
  set s : ℂ := (σ : ℝ) + (y : ℂ) * Complex.I
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = y := by simp [s]
  have hs3 : 3 ≤ |s.im| := by rw [hsim]; exact hy
  have hy1 : 1 ≤ |y| := by linarith
  have hypos : 0 < |y| := by linarith
  let num : ℝ := (Real.cos (theta s.im)) ^ (-Z.M) +
    (Real.cos (theta s.im)) ^ (-Z.M₂) + (Z.N : ℝ) / |s.im|
  -- Step 1: Stirling
  have hΓ := Z.hΓ s hsre hs3
  have h1 : ‖Z.ζ s‖ * (Z.cΓ * Real.exp (-Real.pi * |s.im| / 2) * |s.im| ^ p) ≤
      ‖Z.Φ s‖ := by
    rw [Z.hΦ s hsre hs3, norm_mul, mul_comm ‖Complex.Gamma s‖]
    exact mul_le_mul_of_nonneg_left hΓ (norm_nonneg _)
  -- Step 2: divide the contour estimate by the independent Stirling constant.
  have h3 : ‖Z.ζ s‖ * (Real.exp (-Real.pi * |s.im| / 2) * |s.im| ^ p) ≤
      Z.C / Z.cΓ * (Real.exp (-theta s.im * s.im) * num) := by
    calc ‖Z.ζ s‖ * (Real.exp (-Real.pi * |s.im| / 2) * |s.im| ^ p)
        ≤ (Real.exp (-theta s.im * s.im) * Z.C * num) / Z.cΓ := by
          apply (le_div_iff₀ Z.hcΓ).mpr
          calc _ = ‖Z.ζ s‖ *
                (Z.cΓ * Real.exp (-Real.pi * |s.im| / 2) * |s.im| ^ p) := by ring
            _ ≤ ‖Z.Φ s‖ := h1
            _ ≤ Real.exp (-theta s.im * s.im) * Z.C * num := norm_Phi_le n δ Z s hsre hs3
      _ = Z.C / Z.cΓ * (Real.exp (-theta s.im * s.im) * num) := by ring
  -- Step 3: the numerator is at most `K |y|^{M + Z.M₂}`
  have hcosM := cos_theta_rpow_neg y Z.M hy Z.hM
  have hcosB := cos_theta_rpow_neg y Z.M₂ hy Z.hM₂
  have hnum : num ≤ K * |y| ^ (Z.M + Z.M₂) := by
    have hnum' : num = (Real.cos (theta y)) ^ (-Z.M) +
        (Real.cos (theta y)) ^ (-Z.M₂) + (Z.N : ℝ) / |y| := by
      simp only [num, hsim]
    rw [hnum']
    have hp1 : (Real.pi / 2) ^ Z.M * |y| ^ Z.M ≤
        (Real.pi / 2) ^ Z.M * |y| ^ (Z.M + Z.M₂) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith [Z.hM₂]))
        (Real.rpow_nonneg (by positivity) _)
    have hp2 : (Real.pi / 2) ^ (Z.M₂) * |y| ^ (Z.M₂) ≤
        (Real.pi / 2) ^ (Z.M₂) * |y| ^ (Z.M + Z.M₂) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy1 (by linarith [Z.hM]))
        (Real.rpow_nonneg (by positivity) _)
    have hp3 : (Z.N : ℝ) / |y| ≤ (Z.N : ℝ) * |y| ^ (Z.M + Z.M₂) := by
      have hq : 1 ≤ |y| ^ (Z.M + Z.M₂) := by
        have : (1 : ℝ) = |y| ^ (0 : ℝ) := by simp
        rw [this]
        exact Real.rpow_le_rpow_of_exponent_le hy1
          (by linarith [Z.hM, Z.hM₂])
      calc (Z.N : ℝ) / |y| ≤ (Z.N : ℝ) := by
            rw [div_le_iff₀ hypos]; nlinarith
        _ = (Z.N : ℝ) * 1 := by ring
        _ ≤ (Z.N : ℝ) * |y| ^ (Z.M + Z.M₂) :=
            mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
    calc (Real.cos (theta y)) ^ (-Z.M) + (Real.cos (theta y)) ^ (-Z.M₂) +
            (Z.N : ℝ) / |y|
        ≤ (Real.pi / 2) ^ Z.M * |y| ^ Z.M +
            (Real.pi / 2) ^ (Z.M₂) * |y| ^ (Z.M₂) + (Z.N : ℝ) / |y| := by
          linarith [hcosM, hcosB]
      _ ≤ (Real.pi / 2) ^ Z.M * |y| ^ (Z.M + Z.M₂) +
            (Real.pi / 2) ^ (Z.M₂) * |y| ^ (Z.M + Z.M₂) +
            (Z.N : ℝ) * |y| ^ (Z.M + Z.M₂) := by linarith [hp1, hp2, hp3]
      _ = K * |y| ^ (Z.M + Z.M₂) := by ring
  -- Step 4: multiply by `exp(π|s.im|/2)`
  have hE : Real.exp (-Real.pi * |s.im| / 2) * Real.exp (Real.pi * |s.im| / 2) = 1 := by
    rw [← Real.exp_add]
    have : -Real.pi * |s.im| / 2 + Real.pi * |s.im| / 2 = 0 := by ring
    rw [this, Real.exp_zero]
  have hE' : Real.exp (-theta s.im * s.im) * Real.exp (Real.pi * |s.im| / 2) = |y| := by
    rw [hsim]; exact exp_theta_cancel y hy1
  let K' : ℝ := Z.C / Z.cΓ * K
  have h5 : ‖Z.ζ s‖ * |s.im| ^ p ≤ K' * |y| ^ (Z.M + Z.M₂) * |y| := by
    calc ‖Z.ζ s‖ * |s.im| ^ p
        = ‖Z.ζ s‖ *
            (Real.exp (-Real.pi * |s.im| / 2) * Real.exp (Real.pi * |s.im| / 2)) *
            |s.im| ^ p := by rw [hE, mul_one]
      _ = ‖Z.ζ s‖ * (Real.exp (-Real.pi * |s.im| / 2) * |s.im| ^ p) *
            Real.exp (Real.pi * |s.im| / 2) := by ring
      _ ≤ (Z.C / Z.cΓ * (Real.exp (-theta s.im * s.im) * num)) *
            Real.exp (Real.pi * |s.im| / 2) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = (Z.C / Z.cΓ * |y|) * num := by rw [← hE']; ring
      _ ≤ (Z.C / Z.cΓ * |y|) * (K * |y| ^ (Z.M + Z.M₂)) :=
          mul_le_mul_of_nonneg_left hnum (mul_nonneg hRatio.le hypos.le)
      _ = (Z.C / Z.cΓ * K) * |y| ^ (Z.M + Z.M₂) * |y| := by ring
  -- Step 5: divide by `|y|^{σ−1/2}`
  have h6 : ‖Z.ζ s‖ ≤ K' * |y| ^ (1 - p + Z.M + Z.M₂) := by
    rw [hsim] at h5
    have hPpos : 0 < |y| ^ p := Real.rpow_pos_of_pos hypos _
    have hinv : (|y| ^ p)⁻¹ = |y| ^ (-p) := (Real.rpow_neg hypos.le p).symm
    have hcomb : |y| ^ (Z.M + Z.M₂) * |y| * |y| ^ (-p) =
        |y| ^ (1 - p + Z.M + Z.M₂) := by
      have hc1 : |y| ^ (Z.M + Z.M₂) * |y| = |y| ^ (Z.M + Z.M₂ + 1) := by
        have hc1' : |y| ^ (Z.M + Z.M₂) * |y| ^ (1 : ℝ) =
            |y| ^ (Z.M + Z.M₂ + 1) :=
          (Real.rpow_add hypos (Z.M + Z.M₂) 1).symm
        rwa [Real.rpow_one] at hc1'
      have hc2 : |y| ^ (Z.M + Z.M₂ + 1) * |y| ^ (-p) =
          |y| ^ (Z.M + Z.M₂ + 1 + (-p)) :=
        (Real.rpow_add hypos (Z.M + Z.M₂ + 1) (-p)).symm
      rw [hc1, hc2]
      congr 1; ring
    calc ‖Z.ζ s‖ ≤ K' * |y| ^ (Z.M + Z.M₂) * |y| / |y| ^ p :=
          (le_div_iff₀ hPpos).mpr h5
      _ = K' * |y| ^ (Z.M + Z.M₂) * |y| * (|y| ^ p)⁻¹ := div_eq_mul_inv _ _
      _ = K' * |y| ^ (Z.M + Z.M₂) * |y| * |y| ^ (-p) := by rw [hinv]
      _ = K' * (|y| ^ (Z.M + Z.M₂) * |y| * |y| ^ (-p)) := by ring
      _ = K' * |y| ^ (1 - p + Z.M + Z.M₂) := by rw [hcomb]
  -- Step 6: `3/2 − σ + M + M₂ ≤ 3 + M + M₂`
  have h7 : K' * |y| ^ (1 - p + Z.M + Z.M₂) ≤ K' * |y| ^ (3 + Z.M + Z.M₂) := by
    refine mul_le_mul_of_nonneg_left ?_ ?_
    · refine Real.rpow_le_rpow_of_exponent_le hy1 ?_
      linarith
    · exact (mul_pos hRatio hK).le
  have hfin : ‖Z.ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I)‖ ≤
      K' * |y| ^ (3 + Z.M + Z.M₂) := by
    have : (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I) = s := by simp [s, σ]
    rw [this]
    exact le_trans h6 h7
  exact hfin

/-- The original form uses the Stirling power on the given vertical line. -/
theorem growth (n : ℕ) (δ : ℝ) (_hδ : 0 < δ) (hδ1 : δ < 1) (Z : SpectralZeta n δ) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C' : ℝ, 0 < C' ∧ ∀ y : ℝ, 3 ≤ |y| →
      ‖Z.ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I)‖ ≤ C' * |y| ^ κ := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  exact growth_with_gamma_power n δ (by linarith) Z

/-- 原题的 `O(|y|^κ)` 形式：在 `|y| → ∞`（`cocompact` 滤子）意义下成立。 -/
theorem growth_isBigO (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (Z : SpectralZeta n δ) :
    ∃ κ : ℝ, 0 < κ ∧
      (fun y : ℝ => Z.ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I))
        =O[Filter.cocompact ℝ] (fun y : ℝ => (|y| : ℝ) ^ κ) := by
  obtain ⟨κ, hκ, C', hC', hbound⟩ := growth n δ hδ hδ1 Z
  refine ⟨κ, hκ, ?_⟩
  refine Asymptotics.IsBigO.of_bound C' ?_
  filter_upwards [isCompact_Icc.compl_mem_cocompact (s := Set.Icc (-3 : ℝ) 3)] with y hy
  have hy3 : 3 ≤ |y| := by
    have hnot : y ∉ Set.Icc (-3 : ℝ) 3 := hy
    rw [Set.mem_Icc] at hnot
    by_cases hpos : 0 ≤ y
    · have : 3 < y := by
        by_contra hcon
        exact hnot ⟨by linarith, not_lt.mp hcon⟩
      rw [abs_of_nonneg hpos]; linarith
    · have hneg : y < 0 := not_le.mp hpos
      have : y < -3 := by
        by_contra hcon
        have hge : -3 ≤ y := not_lt.mp hcon
        exact hnot ⟨hge, by linarith⟩
      rw [abs_of_neg hneg]; linarith
  have hb := hbound y hy3
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) κ)]
  exact hb

/-! ### 5. 由热迹界推出两段积分估计（文字证明中 C7 的形式化）

`RayData` 只保留热迹在射线上的两条界（(1) 与远端衰减）和极点系数的界；
下面把 `A`（近端）与 `B`（远端）**定义为具体的积分**，并把这些界证成定理。 -/

/-- 复时间热核 `K z = Tr e^{-zP}` 在射线 `z = r e^{iθ}` 上的数据。 -/
structure RayData (α : ℝ) where
  K : ℂ → ℂ
  a0 : ℝ
  h : ℝ
  M : ℝ
  C : ℝ
  hC : 0 < C
  hM : 0 ≤ M
  /-- (1)：扣除 `a0 z^{-α}` 与零模 `h` 后的近端角度一致界 -/
  hHeat : ∀ (θ r : ℝ), -(Real.pi / 2) < θ → θ < Real.pi / 2 → 0 < r → r ≤ 1 →
    ‖K ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
      (a0 : ℂ) * Complex.exp (((-(α * θ) : ℝ) : ℂ) * Complex.I) *
        ((r : ℂ) ^ ((-α : ℝ) : ℂ)) - (h : ℂ)‖
      ≤ C * (Real.cos θ) ^ (-M) * r ^ (1 - α)
  /-- 远端（`r ≥ 1`）沿射线的衰减，来自实轴 Weyl 界 -/
  hFar : ∀ (θ r : ℝ), -(Real.pi / 2) < θ → θ < Real.pi / 2 → 1 ≤ r →
    ‖K ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - (h : ℂ)‖
      ≤ C * (Real.cos θ) ^ (-α) * r ^ (-α)
  ha0 : |a0| ≤ C
  hh : |h| ≤ C

/-- 近端积分 `∫_0^1 r^{s-1}(K(re^{iθ}) - a0 e^{-iαθ}r^{-α} - h) dr`。 -/
noncomputable def nearPart {α : ℝ} (D : RayData α) (θ : ℝ) (s : ℂ) : ℂ :=
  ∫ r in (0 : ℝ)..1, (r : ℂ) ^ (s - 1) *
    (D.K ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
      (D.a0 : ℂ) * Complex.exp (((-(α * θ) : ℝ) : ℂ) * Complex.I) *
        ((r : ℂ) ^ ((-α : ℝ) : ℂ)) - (D.h : ℂ))

/-- 远端积分 `∫_1^∞ r^{s-1}(K(re^{iθ}) - h) dr`。 -/
noncomputable def farPart {α : ℝ} (D : RayData α) (θ : ℝ) (s : ℂ) : ℂ :=
  ∫ r in Set.Ioi (1 : ℝ), (r : ℂ) ^ (s - 1) *
    (D.K ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - (D.h : ℂ))

/-- 近端估计：`‖A‖ ≤ C (cos θ)^{-M} / (σ + 1 - α)`，只要 `σ > α - 1`。 -/
theorem norm_nearPart_le {α : ℝ} (D : RayData α) {θ : ℝ} (hθ0 : -(Real.pi / 2) < θ)
    (hθ1 : θ < Real.pi / 2) {s : ℂ} (hs : α - 1 < s.re) :
    ‖nearPart D θ s‖ ≤ D.C * (Real.cos θ) ^ (-D.M) / (s.re - α + 1) := by
  set c := Real.cos θ with hcdef
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨hθ0, hθ1⟩
  have hp : -1 < s.re - α := by linarith
  have hkey : ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      ‖(r : ℂ) ^ (s - 1) *
        (D.K ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
          (D.a0 : ℂ) * Complex.exp (((-(α * θ) : ℝ) : ℂ) * Complex.I) *
            ((r : ℂ) ^ ((-α : ℝ) : ℂ)) - (D.h : ℂ))‖
      ≤ D.C * c ^ (-D.M) * r ^ (s.re - α) := by
    intro r hr
    obtain ⟨hr0, hr1⟩ := hr
    have hpow1 : ‖(r : ℂ) ^ (s - 1)‖ = r ^ (s.re - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hr0]; simp
    rw [norm_mul, hpow1]
    have h1 := D.hHeat θ r hθ0 hθ1 hr0 hr1
    have h2 : 0 ≤ r ^ (s.re - 1) := Real.rpow_nonneg hr0.le _
    calc r ^ (s.re - 1) * ‖D.K ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
          (D.a0 : ℂ) * Complex.exp (((-(α * θ) : ℝ) : ℂ) * Complex.I) *
            ((r : ℂ) ^ ((-α : ℝ) : ℂ)) - (D.h : ℂ)‖
        ≤ r ^ (s.re - 1) * (D.C * c ^ (-D.M) * r ^ (1 - α)) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = D.C * c ^ (-D.M) * (r ^ (s.re - 1) * r ^ (1 - α)) := by ring
      _ = D.C * c ^ (-D.M) * r ^ (s.re - α) := by
          rw [← Real.rpow_add hr0]; ring_nf
  calc ‖nearPart D θ s‖
      = ‖∫ r in (0 : ℝ)..1, (r : ℂ) ^ (s - 1) *
          (D.K ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
            (D.a0 : ℂ) * Complex.exp (((-(α * θ) : ℝ) : ℂ) * Complex.I) *
              ((r : ℂ) ^ ((-α : ℝ) : ℂ)) - (D.h : ℂ))‖ := by rw [nearPart]
    _ ≤ ∫ r in (0 : ℝ)..1, D.C * c ^ (-D.M) * r ^ (s.re - α) := by
        refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ ?_
        · exact Filter.Eventually.of_forall (fun r hr => hkey r hr)
        · exact (intervalIntegral.intervalIntegrable_rpow' hp).const_mul _
    _ = D.C * c ^ (-D.M) * ∫ r in (0 : ℝ)..1, r ^ (s.re - α) := by
        rw [intervalIntegral.integral_const_mul]
    _ = D.C * c ^ (-D.M) * (1 / (s.re - α + 1)) := by
        have hp1 : s.re - α + 1 ≠ 0 := by linarith
        have hb : (1 ^ (s.re - α + 1) - 0 ^ (s.re - α + 1)) / (s.re - α + 1)
            = 1 / (s.re - α + 1) := by
          rw [Real.one_rpow, Real.zero_rpow hp1, sub_zero]
        rw [integral_rpow (Or.inl hp), hb]
    _ = D.C * c ^ (-D.M) / (s.re - α + 1) := by ring

/-- 远端估计：`‖B‖ ≤ C (cos θ)^{-α} / (α - σ)`，只要 `σ < α`。 -/
theorem norm_farPart_le {α : ℝ} (D : RayData α) {θ : ℝ} (hθ0 : -(Real.pi / 2) < θ)
    (hθ1 : θ < Real.pi / 2) {s : ℂ} (hs : s.re < α) :
    ‖farPart D θ s‖ ≤ D.C * (Real.cos θ) ^ (-α) / (α - s.re) := by
  set c := Real.cos θ with hcdef
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨hθ0, hθ1⟩
  have hp : s.re - α - 1 < -1 := by linarith
  have hkey : ∀ r ∈ Set.Ioi (1 : ℝ),
      ‖(r : ℂ) ^ (s - 1) *
        (D.K ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - (D.h : ℂ))‖
      ≤ D.C * c ^ (-α) * r ^ (s.re - α - 1) := by
    intro r hr
    have hr1 : 0 < r := by linarith [Set.mem_Ioi.mp hr]
    have hpow1 : ‖(r : ℂ) ^ (s - 1)‖ = r ^ (s.re - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hr1]; simp
    rw [norm_mul, hpow1]
    have h1 := D.hFar θ r hθ0 hθ1 (Set.mem_Ioi.mp hr).le
    have h2 : 0 ≤ r ^ (s.re - 1) := Real.rpow_nonneg hr1.le _
    calc r ^ (s.re - 1) * ‖D.K ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - (D.h : ℂ)‖
        ≤ r ^ (s.re - 1) * (D.C * c ^ (-α) * r ^ (-α)) :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = D.C * c ^ (-α) * (r ^ (s.re - 1) * r ^ (-α)) := by ring
      _ = D.C * c ^ (-α) * r ^ (s.re - 1 + -α) := by rw [Real.rpow_add hr1]
      _ = D.C * c ^ (-α) * r ^ (s.re - α - 1) := by ring_nf
  have hg : MeasureTheory.Integrable (fun r : ℝ => D.C * c ^ (-α) * r ^ (s.re - α - 1))
      (MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hbase := integrableOn_Ioi_rpow_of_lt (a := s.re - α - 1)
      (c := 1) hp zero_lt_one
    exact hbase.const_mul _
  calc ‖farPart D θ s‖
      = ‖∫ r in Set.Ioi (1 : ℝ), (r : ℂ) ^ (s - 1) *
          (D.K ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - (D.h : ℂ))‖ := by rw [farPart]
    _ ≤ ∫ r in Set.Ioi (1 : ℝ), D.C * c ^ (-α) * r ^ (s.re - α - 1) := by
        refine MeasureTheory.norm_integral_le_of_norm_le hg ?_
        filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with r hr
        exact hkey r hr
    _ = D.C * c ^ (-α) * ∫ r in Set.Ioi (1 : ℝ), r ^ (s.re - α - 1) := by
        rw [MeasureTheory.integral_const_mul]
    _ = D.C * c ^ (-α) * (-(1 : ℝ) ^ (s.re - α - 1 + 1) / (s.re - α - 1 + 1)) := by
        rw [integral_Ioi_rpow_of_lt hp zero_lt_one]
    _ = D.C * c ^ (-α) / (α - s.re) := by
        have h1 : s.re - α - 1 + 1 = s.re - α := by ring
        rw [Real.one_rpow, h1]
        have h2 : -(1 : ℝ) / (s.re - α) = 1 / (α - s.re) := by
          have hne : s.re - α ≠ 0 := by linarith
          have hne2 : α - s.re ≠ 0 := by linarith
          field_simp
          ring
        rw [h2]
        ring

/-! ### 6. 组装：把 `RayData` 变成 `SpectralZeta`

这一步把 §5 的两条积分估计接到 §1–§4 的抽象定理上。此后受信假设只剩：
`hHeat`（热迹近端界）、`hFar`（远端衰减）、极点系数界、表示式 `hrep`、复 Γ 竖直线下界。 -/

/-- 主定理的最终形式（除几何输入外全部已证）。 -/
theorem growth_from_heat_with_gamma_power (n : ℕ) (δ : ℝ) {p : ℝ} (hp : -2 ≤ p) (hδ : 0 < δ) (hδ1 : δ < 1)
    (D : RayData ((n : ℝ) / 2)) (a : ℕ → ℝ) (ha : ∀ j : ℕ, |a j| ≤ D.C)
    (ζ : ℂ → ℂ)
    (hrep : ∀ s : ℂ, s.re = (n : ℝ) / 2 - δ → 3 ≤ |s.im| →
      Complex.Gamma s * ζ s =
        Complex.exp ((theta s.im : ℂ) * s * Complex.I) *
          (nearPart D (theta s.im) s + farPart D (theta s.im) s) +
        ∑ j ∈ Finset.range (n + 1), (a j : ℂ) *
          Complex.exp ((theta s.im : ℂ) * (s - (beta n j : ℂ)) * Complex.I) /
            (s - (beta n j : ℂ)))
    (cΓ : ℝ) (hcΓ : 0 < cΓ)
    (hΓ : ∀ s : ℂ, s.re = (n : ℝ) / 2 - δ → 3 ≤ |s.im| →
      cΓ * Real.exp (-Real.pi * |s.im| / 2) * |s.im| ^ p
        ≤ ‖Complex.Gamma s‖) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C' : ℝ, 0 < C' ∧ ∀ y : ℝ, 3 ≤ |y| →
      ‖ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I)‖ ≤ C' * |y| ^ κ := by
  have h1d : 0 < 1 - δ := by linarith
  set Cb : ℝ := D.C / (1 - δ) + D.C / δ + D.C + ((n : ℝ) + 1) * D.C + 1 with hCbdef
  have hCb : 0 < Cb := by
    rw [hCbdef]
    have h2 : 0 < D.C / (1 - δ) := div_pos D.hC h1d
    have h3 : 0 < D.C / δ := div_pos D.hC hδ
    have h4 : 0 < ((n : ℝ) + 1) * D.C := mul_pos (by positivity) D.hC
    have h6 : (0 : ℝ) < D.C / (1 - δ) + D.C / δ := add_pos h2 h3
    have h7 : (0 : ℝ) < D.C / (1 - δ) + D.C / δ + D.C := add_pos h6 D.hC
    have h8 : (0 : ℝ) < D.C / (1 - δ) + D.C / δ + D.C + ((n : ℝ) + 1) * D.C :=
      add_pos h7 h4
    exact add_pos h8 one_pos
  have hArec : D.C / (1 - δ) ≤ Cb := by
    rw [hCbdef]
    have h2 : 0 ≤ D.C / δ := (div_pos D.hC hδ).le
    have h3 : 0 ≤ ((n : ℝ) + 1) * D.C := (mul_pos (by positivity) D.hC).le
    have h5 : 0 ≤ D.C := D.hC.le
    linarith
  have hBrec : D.C / δ ≤ Cb := by
    rw [hCbdef]
    have h2 : 0 ≤ D.C / (1 - δ) := (div_pos D.hC h1d).le
    have h3 : 0 ≤ ((n : ℝ) + 1) * D.C := (mul_pos (by positivity) D.hC).le
    have h5 : 0 ≤ D.C := D.hC.le
    linarith
  have harec : D.C ≤ Cb := by
    rw [hCbdef]
    have h2 : 0 ≤ D.C / (1 - δ) := (div_pos D.hC h1d).le
    have h3 : 0 ≤ D.C / δ := (div_pos D.hC hδ).le
    have h4 : 0 ≤ ((n : ℝ) + 1) * D.C := (mul_pos (by positivity) D.hC).le
    have h5 : 0 ≤ D.C := D.hC.le
    linarith
  let Z : SpectralZeta n δ p :=
    { ζ := ζ
      Φ := fun s => Complex.exp ((theta s.im : ℂ) * s * Complex.I) *
          (nearPart D (theta s.im) s + farPart D (theta s.im) s) +
        ∑ j ∈ Finset.range (n + 1), (a j : ℂ) *
          Complex.exp ((theta s.im : ℂ) * (s - (beta n j : ℂ)) * Complex.I) /
            (s - (beta n j : ℂ))
      A := fun s => nearPart D (theta s.im) s
      B := fun s => farPart D (theta s.im) s
      N := n + 1
      a := a
      M := D.M
      M₂ := (n : ℝ) / 2
      C := Cb
      cΓ := cΓ
      hC := hCb
      hM := D.hM
      hM₂ := by positivity
      hcΓ := hcΓ
      hΦ := fun s hsre hs3 => (hrep s hsre hs3).symm
      hrep := fun s _ _ => rfl
      hA := fun s hsre hs3 => by
        have hmem := theta_mem_Ioo s.im hs3
        have hs : (n : ℝ) / 2 - 1 < s.re := by rw [hsre]; linarith
        have h0 := norm_nearPart_le D hmem.1 hmem.2 hs
        have hx : s.re - (n : ℝ) / 2 + 1 = 1 - δ := by rw [hsre]; ring
        rw [hx] at h0
        have hc : 0 ≤ (Real.cos (theta s.im)) ^ (-D.M) :=
          Real.rpow_nonneg (Real.cos_pos_of_mem_Ioo ⟨hmem.1, hmem.2⟩).le _
        calc ‖nearPart D (theta s.im) s‖
            ≤ D.C * (Real.cos (theta s.im)) ^ (-D.M) / (1 - δ) := h0
          _ = (D.C / (1 - δ)) * (Real.cos (theta s.im)) ^ (-D.M) := by ring
          _ ≤ Cb * (Real.cos (theta s.im)) ^ (-D.M) :=
              mul_le_mul_of_nonneg_right hArec hc
      hB := fun s hsre hs3 => by
        have hmem := theta_mem_Ioo s.im hs3
        have hs : s.re < (n : ℝ) / 2 := by rw [hsre]; linarith
        have h0 := norm_farPart_le D hmem.1 hmem.2 hs
        have hx : (n : ℝ) / 2 - s.re = δ := by rw [hsre]; ring
        rw [hx] at h0
        have hc : 0 ≤ (Real.cos (theta s.im)) ^ (-((n : ℝ) / 2)) :=
          Real.rpow_nonneg (Real.cos_pos_of_mem_Ioo ⟨hmem.1, hmem.2⟩).le _
        calc ‖farPart D (theta s.im) s‖
            ≤ D.C * (Real.cos (theta s.im)) ^ (-((n : ℝ) / 2)) / δ := h0
          _ = (D.C / δ) * (Real.cos (theta s.im)) ^ (-((n : ℝ) / 2)) := by ring
          _ ≤ Cb * (Real.cos (theta s.im)) ^ (-((n : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right hBrec hc
      ha := fun j => le_trans (ha j) harec
      hΓ := hΓ }
  exact growth_with_gamma_power n δ hp Z

theorem growth_from_heat (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (D : RayData ((n : ℝ) / 2)) (a : ℕ → ℝ) (ha : ∀ j : ℕ, |a j| ≤ D.C)
    (ζ : ℂ → ℂ)
    (hrep : ∀ s : ℂ, s.re = (n : ℝ) / 2 - δ → 3 ≤ |s.im| →
      Complex.Gamma s * ζ s =
        Complex.exp ((theta s.im : ℂ) * s * Complex.I) *
          (nearPart D (theta s.im) s + farPart D (theta s.im) s) +
        ∑ j ∈ Finset.range (n + 1), (a j : ℂ) *
          Complex.exp ((theta s.im : ℂ) * (s - (beta n j : ℂ)) * Complex.I) /
            (s - (beta n j : ℂ)))
    (cΓ : ℝ) (hcΓ : 0 < cΓ)
    (hΓ : ∀ s : ℂ, s.re = (n : ℝ) / 2 - δ → 3 ≤ |s.im| →
      cΓ * Real.exp (-Real.pi * |s.im| / 2) * |s.im| ^ ((n : ℝ) / 2 - δ - 1 / 2)
        ≤ ‖Complex.Gamma s‖) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C' : ℝ, 0 < C' ∧ ∀ y : ℝ, 3 ≤ |y| →
      ‖ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I)‖ ≤ C' * |y| ^ κ := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  exact growth_from_heat_with_gamma_power n δ (by linarith) hδ hδ1 D a ha ζ hrep cΓ hcΓ hΓ


/-- The near input is the remainder of the full trace. The far input uses the
positive-spectrum trace. The coefficient of the zero-mode term is `-h`. -/
structure SplitRayData (α : ℝ) where
  K : ℂ → ℂ
  a0 : ℝ
  h : ℝ
  M : ℝ
  C : ℝ
  hC : 0 < C
  hM : 0 ≤ M
  hHeat : ∀ (θ r : ℝ), -(Real.pi / 2) < θ → θ < Real.pi / 2 → 0 < r → r ≤ 1 →
    ‖K ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
      (a0 : ℂ) * Complex.exp (((-(α * θ) : ℝ) : ℂ) * Complex.I) *
        ((r : ℂ) ^ ((-α : ℝ) : ℂ))‖
      ≤ C * (Real.cos θ) ^ (-M) * r ^ (1 - α)
  hFar : ∀ (θ r : ℝ), -(Real.pi / 2) < θ → θ < Real.pi / 2 → 1 ≤ r →
    ‖K ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - (h : ℂ)‖
      ≤ C * (Real.cos θ) ^ (-α) * r ^ (-α)
  ha0 : |a0| ≤ C
  hh : |h| ≤ C

noncomputable def SplitRayData.near {α : ℝ} (D : SplitRayData α) (θ : ℝ) (s : ℂ) : ℂ :=
  ∫ r in (0 : ℝ)..1, (r : ℂ) ^ (s - 1) *
    (D.K ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) -
      (D.a0 : ℂ) * Complex.exp (((-(α * θ) : ℝ) : ℂ) * Complex.I) *
        ((r : ℂ) ^ ((-α : ℝ) : ℂ)))

noncomputable def SplitRayData.far {α : ℝ} (D : SplitRayData α) (θ : ℝ) (s : ℂ) : ℂ :=
  ∫ r in Set.Ioi (1 : ℝ), (r : ℂ) ^ (s - 1) *
    (D.K ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - (D.h : ℂ))

private lemma ray_arg_norm {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, Complex.norm_exp]
  simp

/-- A piecewise auxiliary trace lets us reuse both existing integral estimates.
The enlarged constant covers the far bound at the shared endpoint `r = 1`. -/
private noncomputable def splitAsRayData {α : ℝ} (D : SplitRayData α) (hα : 0 ≤ α) : RayData α :=
  { K := fun z => if ‖z‖ ≤ 1 then D.K z else D.K z - (D.h : ℂ)
    a0 := D.a0
    h := 0
    M := D.M
    C := D.C + |D.h|
    hC := add_pos_of_pos_of_nonneg D.hC (abs_nonneg _)
    hM := D.hM
    hHeat := by
      intro θ r hθ0 hθ1 hr0 hr1
      simp only [ray_arg_norm hr0.le, ite_eq_left hr1, Complex.ofReal_zero, sub_zero]
      refine (D.hHeat θ r hθ0 hθ1 hr0 hr1).trans ?_
      have hc := Real.cos_pos_of_mem_Ioo ⟨hθ0, hθ1⟩
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg D.h))
          (Real.rpow_nonneg hc.le _)) (Real.rpow_nonneg hr0.le _)
    hFar := by
      intro θ r hθ0 hθ1 hr1
      have hc := Real.cos_pos_of_mem_Ioo ⟨hθ0, hθ1⟩
      have hr0 : 0 ≤ r := zero_le_one.trans hr1
      simp only [ray_arg_norm hr0, Complex.ofReal_zero, sub_zero]
      rcases hr1.eq_or_lt with hr | hr
      · subst r
        simp only [le_refl, ite_true, Real.one_rpow, mul_one]
        have hc1 : 1 ≤ Real.cos θ ^ (-α) := by
          rw [← Real.rpow_zero (Real.cos θ)]
          exact Real.rpow_le_rpow_of_exponent_ge hc (Real.cos_le_one θ) (neg_nonpos.mpr hα)
        calc ‖D.K ((1 : ℝ) * Complex.exp ((θ : ℂ) * Complex.I))‖
            ≤ ‖D.K ((1 : ℝ) * Complex.exp ((θ : ℂ) * Complex.I)) - (D.h : ℂ)‖ + |D.h| := by
              simpa only [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] using
                norm_add_le (D.K ((1 : ℝ) * Complex.exp ((θ : ℂ) * Complex.I)) - (D.h : ℂ))
                  (D.h : ℂ)
          _ ≤ D.C * Real.cos θ ^ (-α) + |D.h| := by
              simpa only [Real.one_rpow, mul_one] using
                add_le_add_left (D.hFar θ 1 hθ0 hθ1 le_rfl) |D.h|
          _ ≤ (D.C + |D.h|) * Real.cos θ ^ (-α) := by
              rw [add_mul]
              exact add_le_add_right (le_mul_of_one_le_right (abs_nonneg _) hc1) _
      · rw [ite_eq_right (not_le.mpr hr)]
        refine (D.hFar θ r hθ0 hθ1 hr1).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg D.h))
            (Real.rpow_nonneg hc.le _)) (Real.rpow_nonneg hr0 _)
    ha0 := D.ha0.trans (le_add_of_nonneg_right (abs_nonneg _))
    hh := by simpa only [abs_zero] using (add_pos_of_pos_of_nonneg D.hC (abs_nonneg D.h)).le }

private lemma near_splitAsRayData {α : ℝ} (D : SplitRayData α) (hα : 0 ≤ α)
    (θ : ℝ) (s : ℂ) : nearPart (splitAsRayData D hα) θ s = D.near θ s := by
  unfold nearPart SplitRayData.near
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le zero_le_one] at hr
  simp only [splitAsRayData, ray_arg_norm hr.1, ite_eq_left hr.2, Complex.ofReal_zero, sub_zero]

private lemma far_splitAsRayData {α : ℝ} (D : SplitRayData α) (hα : 0 ≤ α)
    (θ : ℝ) (s : ℂ) : farPart (splitAsRayData D hα) θ s = D.far θ s := by
  unfold farPart SplitRayData.far
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 1 < r := hr
  simp only [splitAsRayData, ray_arg_norm (zero_le_one.trans hr'.le), ite_eq_right (not_le.mpr hr'),
    Complex.ofReal_zero, sub_zero]

private noncomputable def splitPoleCoeffs (n : ℕ) (a0 h : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then a0 else if j = n then -h else 0

private lemma splitPoleSum (n : ℕ) (hn : 1 ≤ n) (a0 h : ℝ) (θ : ℝ) (s : ℂ) :
    (∑ j ∈ Finset.range (n + 1), (splitPoleCoeffs n a0 h j : ℂ) *
      Complex.exp ((θ : ℂ) * (s - (beta n j : ℂ)) * Complex.I) / (s - (beta n j : ℂ))) =
      (a0 : ℂ) * Complex.exp ((θ : ℂ) * (s - (((n : ℝ) / 2) : ℂ)) * Complex.I) /
        (s - (((n : ℝ) / 2) : ℂ)) -
      (h : ℂ) * Complex.exp ((θ : ℂ) * s * Complex.I) / s := by
  have hn0 : n ≠ 0 := by omega
  rw [Finset.sum_range_succ, Finset.sum_eq_single 0]
  · simp [splitPoleCoeffs, hn0, beta, sub_eq_add_neg, neg_mul, neg_div]
  · intro j hj hj0
    have hjn : j ≠ n := ne_of_lt (Finset.mem_range.mp hj)
    simp [splitPoleCoeffs, hj0, hjn]
  · simp [Nat.pos_of_ne_zero hn0]

/-- Growth from the full-trace near estimate and the centered far estimate. The
representation is assumed on the ray `theta s.im` and has two explicit terms. -/
theorem growth_from_split_heat (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) {p : ℝ} (hp : -2 ≤ p) (hδ : 0 < δ) (hδ1 : δ < 1)
    (D : SplitRayData ((n : ℝ) / 2)) (ζ : ℂ → ℂ)
    (hrep : ∀ s : ℂ, s.re = (n : ℝ) / 2 - δ → 3 ≤ |s.im| →
      Complex.Gamma s * ζ s =
        Complex.exp ((theta s.im : ℂ) * s * Complex.I) *
          (D.near (theta s.im) s + D.far (theta s.im) s) +
        ((D.a0 : ℂ) * Complex.exp ((theta s.im : ℂ) * (s - (((n : ℝ) / 2) : ℂ)) * Complex.I) /
          (s - (((n : ℝ) / 2) : ℂ)) -
        (D.h : ℂ) * Complex.exp ((theta s.im : ℂ) * s * Complex.I) / s))
    (cΓ : ℝ) (hcΓ : 0 < cΓ)
    (hΓ : ∀ s : ℂ, s.re = (n : ℝ) / 2 - δ → 3 ≤ |s.im| →
      cΓ * Real.exp (-Real.pi * |s.im| / 2) * |s.im| ^ p
        ≤ ‖Complex.Gamma s‖) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C' : ℝ, 0 < C' ∧ ∀ y : ℝ, 3 ≤ |y| →
      ‖ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I)‖ ≤ C' * |y| ^ κ := by
  have hα : 0 ≤ (n : ℝ) / 2 := by positivity
  apply growth_from_heat_with_gamma_power n δ hp hδ hδ1 (splitAsRayData D hα) (splitPoleCoeffs n D.a0 D.h)
    ?_ ζ ?_ cΓ hcΓ hΓ
  · intro j
    change |splitPoleCoeffs n D.a0 D.h j| ≤ D.C + |D.h|
    unfold splitPoleCoeffs
    split
    · exact D.ha0.trans (le_add_of_nonneg_right (abs_nonneg _))
    · split
      · rw [abs_neg]
        exact le_add_of_nonneg_left D.hC.le
      · rw [abs_zero]
        exact add_nonneg D.hC.le (abs_nonneg _)
  · intro s hsre hsim
    rw [near_splitAsRayData, far_splitAsRayData, splitPoleSum n hn]
    exact hrep s hsre hsim

/-! ### 7. 非空性检验：`RayData` 至少有一个实例（排除空洞假设） -/

/-- 平凡实例：`K ≡ a0`、`h = 0`、`α = 0`、`M = 0` 满足全部条件。
这说明 `RayData` 的假设组不自相矛盾。 -/
example : RayData 0 :=
  { K := fun _ => 1
    a0 := 1
    h := 0
    M := 0
    C := 1
    hC := one_pos
    hM := le_refl 0
    hHeat := by
      intro θ r _ _ hr0 _
      simp
      linarith
    hFar := by
      intro θ r _ _ _
      simp
    ha0 := by norm_num
    hh := by norm_num }

/-! ### 8. 公理审计 -/

#print axioms ZetaGrowth.growth
#print axioms ZetaGrowth.growth_from_heat
#print axioms ZetaGrowth.growth_isBigO
#print axioms ZetaGrowth.norm_nearPart_le
#print axioms ZetaGrowth.norm_farPart_le
#print axioms ZetaGrowth.cos_theta_rpow_neg
#print axioms ZetaGrowth.theta_mem_Ioo

end ZetaGrowth

-- Audit: the axioms used by the main theorem.
#print axioms ZetaGrowth.growth
