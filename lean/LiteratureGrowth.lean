import Mathlib

namespace LiteratureGrowth

/-- Transfer the global frequency-zeta bounds to the Laplace-zeta line.
The two hypotheses are the bounds for the smoothed term and the diagonal remainder. -/
theorem growth_of_decomposition (n δ : ℝ) (hδ : 0 < δ)
    (ζ Z₀ Z₁ : ℂ → ℂ) {A B : ℝ}
    (hEq : ∀ y : ℝ, ζ ((n / 2 - δ : ℝ) + y * Complex.I) =
      Z₀ ((n - 2 * δ : ℝ) + (2 * y : ℝ) * Complex.I) +
      Z₁ ((n - 2 * δ : ℝ) + (2 * y : ℝ) * Complex.I))
    (h₀ : ∀ v : ℝ, 1 ≤ |v| → ‖Z₀ ((n - 2 * δ : ℝ) + v * Complex.I)‖ ≤ A)
    (h₁ : ∀ v : ℝ, 1 ≤ |v| → ‖Z₁ ((n - 2 * δ : ℝ) + v * Complex.I)‖ ≤ B * |v| ^ (2 * δ)) :
    (fun y : ℝ => ζ ((n / 2 - δ : ℝ) + y * Complex.I))
      =O[Filter.cocompact ℝ] (fun y : ℝ => |y| ^ (2 * δ)) := by
  refine Asymptotics.IsBigO.of_bound (|A| + B * 2 ^ (2 * δ)) ?_
  filter_upwards [isCompact_Icc.compl_mem_cocompact (s := Set.Icc (-1 : ℝ) 1)] with y hy
  have habs : 1 ≤ |y| := by
    by_contra! h
    exact hy ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
  have hdouble : 1 ≤ |2 * y| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  have hp : 1 ≤ |y| ^ (2 * δ) := by
    simpa using (Real.rpow_le_rpow_of_exponent_le habs (show (0 : ℝ) ≤ 2 * δ by positivity))
  have hr : |2 * y| ^ (2 * δ) = 2 ^ (2 * δ) * |y| ^ (2 * δ) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.mul_rpow (by norm_num) (abs_nonneg y)]
  rw [hEq, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
  calc
    _ ≤ ‖Z₀ ((n - 2 * δ : ℝ) + (2 * y : ℝ) * Complex.I)‖ +
        ‖Z₁ ((n - 2 * δ : ℝ) + (2 * y : ℝ) * Complex.I)‖ := norm_add_le _ _
    _ ≤ A + B * |2 * y| ^ (2 * δ) := add_le_add (h₀ _ hdouble) (h₁ _ hdouble)
    _ ≤ (|A| + B * 2 ^ (2 * δ)) * |y| ^ (2 * δ) := by
      rw [hr, add_mul, mul_assoc]
      exact add_le_add_left ((le_abs_self A).trans (le_mul_of_one_le_right (abs_nonneg A) hp)) _

#print axioms growth_of_decomposition
end LiteratureGrowth
