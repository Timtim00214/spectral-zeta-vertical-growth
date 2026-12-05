import Mathlib

namespace SpectralTail

noncomputable def heat (eig : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' j, Complex.exp (-z * (eig j : ℂ))

/-- The complex heat sum on a right-half-plane ray is dominated by the real
heat sum at its real part. A bound uniform for positive real times yields `hFar`. -/
theorem ray_bound_of_real (eig : ℕ → ℝ) (α C h : ℝ)
    (hs : ∀ t : ℝ, 0 < t → Summable (fun j => Real.exp (-t * eig j)))
    (hb : ∀ t : ℝ, 0 < t → (∑' j, Real.exp (-t * eig j)) ≤ C * t ^ (-α))
    (θ r : ℝ) (hθ₀ : -(Real.pi / 2) < θ) (hθ₁ : θ < Real.pi / 2) (hr : 1 ≤ r) :
    ‖((h : ℂ) + heat eig ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) - (h : ℂ)‖
      ≤ C * (Real.cos θ) ^ (-α) * r ^ (-α) := by
  let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hr₀ : 0 < r := by linarith
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ₀, hθ₁⟩
  have hzr : z.re = r * Real.cos θ := by
    simp [z, Complex.mul_re, Complex.exp_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  have hnorm (j : ℕ) : ‖Complex.exp (-z * (eig j : ℂ))‖ = Real.exp (-(r * Real.cos θ) * eig j) := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re, hzr]
  have hs' : Summable (fun j : ℕ => ‖Complex.exp (-z * (eig j : ℂ))‖) := by
    simpa only [hnorm] using hs (r * Real.cos θ) (mul_pos hr₀ hc)
  change ‖((h : ℂ) + heat eig z) - (h : ℂ)‖ ≤ _
  rw [add_sub_cancel_left, heat]
  calc
    _ ≤ ∑' j, ‖Complex.exp (-z * (eig j : ℂ))‖ := norm_tsum_le_tsum_norm hs'
    _ = ∑' j, Real.exp (-(r * Real.cos θ) * eig j) := by simp only [hnorm]
    _ ≤ C * (r * Real.cos θ) ^ (-α) := hb _ (mul_pos hr₀ hc)
    _ = C * (Real.cos θ) ^ (-α) * r ^ (-α) := by
      rw [Real.mul_rpow hr₀.le hc.le]
      ring

open Set MeasureTheory

/-- The real heat trace bound from the eigenvalue lower bound of Weyl order.
The comparison function is integrated from zero, with sample points `j + 1`. -/
theorem real_bound_of_growth (eig : ℕ → ℝ) {α a : ℝ} (hα : 0 < α) (ha : 0 < a)
    (hg : ∀ j : ℕ, a * ((j : ℝ) + 1) ^ (1 / α) ≤ eig j)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun j => Real.exp (-t * eig j)) ∧
      (∑' j, Real.exp (-t * eig j)) ≤ (a ^ (-α) * Real.Gamma (α + 1)) * t ^ (-α) := by
  let p : ℝ := 1 / α
  let b : ℝ := t * a
  let f : ℝ → ℝ := fun x => Real.exp (-b * x ^ p)
  have hp : 0 < p := one_div_pos.mpr hα
  have hb : 0 < b := mul_pos ht ha
  have hanti : AntitoneOn f (Ici 0) := by
    intro x hx y _ hxy
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Real.rpow_le_rpow hx hxy hp.le) (neg_nonpos.mpr hb.le))
  have hint : IntegrableOn f (Ioi 0) := by
    simpa [f] using (integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := p) (s := 0) (b := b) (by norm_num) hp hb)
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x := fun x _ => (Real.exp_pos _).le
  have hmajor : Summable (fun j : ℕ => f (↑(j + 1) : ℝ)) := by
    exact (summable_nat_add_iff 1).2 (hanti.summable_of_integrableOn_Ioi_zero hint hpos)
  have hle (j : ℕ) : Real.exp (-t * eig j) ≤ f (↑(j + 1) : ℝ) := by
    apply Real.exp_le_exp.mpr
    change -t * eig j ≤ -(t * a) * ((↑(j + 1) : ℝ) ^ (1 / α))
    push_cast
    calc
      -t * eig j ≤ -t * (a * ((j : ℝ) + 1) ^ (1 / α)) :=
        mul_le_mul_of_nonpos_left (hg j) (neg_nonpos.mpr ht.le)
      _ = -(t * a) * ((j : ℝ) + 1) ^ (1 / α) := by ring
  have hsum : Summable (fun j => Real.exp (-t * eig j)) :=
    hmajor.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hle
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' j : ℕ, f (↑(j + 1) : ℝ) := hsum.tsum_le_tsum hle hmajor
    _ ≤ ∫ x in Ioi 0, f x := hanti.tsum_add_one_le_integral hint hpos
    _ = (a ^ (-α) * Real.Gamma (α + 1)) * t ^ (-α) := by
      change (∫ x in Ioi 0, Real.exp (-b * x ^ p)) = _
      rw [integral_exp_neg_mul_rpow hp hb]
      have hp_inv : 1 / p = α := by simp [p]
      rw [neg_div, hp_inv]
      change (t * a) ^ (-α) * Real.Gamma (α + 1) = _
      rw [Real.mul_rpow ht.le ha.le]
      ring

/-- A Weyl upper bound on every finite-prefix counting function gives the
corresponding eigenvalue lower bound for a nondecreasing positive sequence. -/
theorem growth_of_weyl_count (eig : ℕ → ℝ) {α A : ℝ} (hα : 0 < α) (hA : 0 < A)
    (heig : ∀ j, 0 < eig j) (hmono : Monotone eig)
    (hcount : ∀ (N : ℕ) (x : ℝ), 0 < x →
      ((Finset.range N).filter (fun j => eig j ≤ x)).card ≤ A * x ^ α) (j : ℕ) :
    (A⁻¹) ^ (1 / α) * ((j : ℝ) + 1) ^ (1 / α) ≤ eig j := by
  classical
  have hfilter : (Finset.range (j + 1)).filter (fun k => eig k ≤ eig j) =
      Finset.range (j + 1) := by
    apply Finset.filter_true_of_mem
    intro k hk
    exact hmono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hc := hcount (j + 1) (eig j) (heig j)
  rw [hfilter, Finset.card_range] at hc
  have hle : A⁻¹ * ((j : ℝ) + 1) ≤ eig j ^ α := by
    rw [← div_eq_inv_mul, div_le_iff₀ hA]
    push_cast at hc
    simpa [mul_comm] using hc
  rw [← Real.mul_rpow (inv_nonneg.mpr hA.le) (by positivity)]
  calc
    _ ≤ (eig j ^ α) ^ (1 / α) := Real.rpow_le_rpow (by positivity) hle (by positivity)
    _ = eig j := by
      rw [← Real.rpow_mul (heig j).le, mul_one_div_cancel hα.ne', Real.rpow_one]

/-- The far-ray shape from a Weyl counting bound for positive eigenvalues. -/
theorem ray_bound_of_weyl_count (eig : ℕ → ℝ) {α A : ℝ} (hα : 0 < α) (hA : 0 < A)
    (heig : ∀ j, 0 < eig j) (hmono : Monotone eig)
    (hcount : ∀ (N : ℕ) (x : ℝ), 0 < x →
      ((Finset.range N).filter (fun j => eig j ≤ x)).card ≤ A * x ^ α) (h : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (θ r : ℝ), -(Real.pi / 2) < θ → θ < Real.pi / 2 → 1 ≤ r →
      ‖((h : ℂ) + heat eig ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) - (h : ℂ)‖
        ≤ C * (Real.cos θ) ^ (-α) * r ^ (-α) := by
  let a : ℝ := (A⁻¹) ^ (1 / α)
  have ha : 0 < a := by dsimp [a]; positivity
  have hreal (t : ℝ) (ht : 0 < t) :=
    real_bound_of_growth eig hα ha (growth_of_weyl_count eig hα hA heig hmono hcount) ht
  refine ⟨a ^ (-α) * Real.Gamma (α + 1), mul_pos (Real.rpow_pos_of_pos ha _) ?_, ?_⟩
  · exact Real.Gamma_pos_of_pos (by linarith)
  · exact ray_bound_of_real eig α _ h (fun t ht => (hreal t ht).1) (fun t ht => (hreal t ht).2)

#print axioms ray_bound_of_real
#print axioms real_bound_of_growth
#print axioms growth_of_weyl_count
#print axioms ray_bound_of_weyl_count

end SpectralTail
