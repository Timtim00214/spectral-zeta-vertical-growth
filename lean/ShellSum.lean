import Mathlib

open Real Set

namespace ShellSum

/-!
# 对数权壳层求和（LPS Corollary 7.2.1 证明的最后一步）

本文件提供两个定理：

1. `lattice_log_weight_le`：格点上的对数权 `Σ_{k ∈ S} (1 + |L - k|)^{-2} ≤ 4`，
   常数与 `L` 及有限集 `S` 都无关。
2. `shell_sum_uniform`：在 Weyl 计数上界下，
   `Σ_j μ_j^{-n} (1 + |L - log μ_j|)^{-2}` 对 `L` 一致有界（并因此可和）。

证明路线：先对每个 `N` 建立有限部分和的一致界 `partial_sum_le`（常数与 `N`、`L` 无关），
再由非负项部分和有界推出 `Summable` 与 `tsum ≤ C`。
-/

private lemma inv_sq_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : y⁻¹ ^ 2 ≤ x⁻¹ ^ 2 := by
  rw [inv_pow, inv_pow]
  exact inv_anti₀ (sq_pos_of_pos hx) (by nlinarith)

private lemma term_le_tel (j : ℕ) :
    ((j : ℝ) + 2)⁻¹ ^ 2 ≤ ((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 2)⁻¹ := by
  have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hsub : ((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 2)⁻¹ = (((j : ℝ) + 1) * ((j : ℝ) + 2))⁻¹ := by
    field_simp
    ring
  rw [hsub, inv_pow]
  exact inv_anti₀ (mul_pos h1 h2) (by nlinarith)

private lemma sum_range_add_two (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j : ℝ) + 2)⁻¹ ^ 2 ≤ 1 := by
  have hle : ∑ j ∈ Finset.range m, ((j : ℝ) + 2)⁻¹ ^ 2 ≤
      ∑ j ∈ Finset.range m, (((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 2)⁻¹) :=
    Finset.sum_le_sum (fun j _ => term_le_tel j)
  have heq : ∑ j ∈ Finset.range m, (((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 2)⁻¹) =
      1 - ((m : ℝ) + 1)⁻¹ := by
    have hconv : ∑ j ∈ Finset.range m, (((j : ℝ) + 1)⁻¹ - ((j : ℝ) + 2)⁻¹) =
        ∑ j ∈ Finset.range m, (((j : ℝ) + 1)⁻¹ - ((((j + 1 : ℕ) : ℝ) + 1)⁻¹)) := by
      apply Finset.sum_congr rfl
      intro j _
      have hc : (((j + 1 : ℕ) : ℝ) + 1) = (j : ℝ) + 2 := by push_cast; ring
      rw [hc]
    rw [hconv, Finset.sum_range_sub' (fun j : ℕ => ((j : ℝ) + 1)⁻¹) m]
    have h0 : (((0 : ℕ) : ℝ) + 1)⁻¹ = 1 := by norm_num
    rw [h0]
  linarith [show (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ by positivity]

private lemma sum_range_succ_inv_sq (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 1)⁻¹ ^ 2 ≤ 2 := by
  rw [Finset.sum_range_succ']
  have hconv : ∑ j ∈ Finset.range m, (((j + 1 : ℕ) : ℝ) + 1)⁻¹ ^ 2 =
      ∑ j ∈ Finset.range m, ((j : ℝ) + 2)⁻¹ ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    have hc : (((j + 1 : ℕ) : ℝ) + 1) = (j : ℝ) + 2 := by push_cast; ring
    rw [hc]
  rw [hconv]
  have h0 : (((0 : ℕ) : ℝ) + 1)⁻¹ ^ 2 = 1 := by norm_num
  rw [h0]
  linarith [sum_range_add_two m]

private lemma sum_range_add_one_inv_sq (N : ℕ) :
    ∑ i ∈ Finset.range N, ((i : ℝ) + 1)⁻¹ ^ 2 ≤ 2 := by
  rcases N with _ | m
  · simp
  · exact sum_range_succ_inv_sq m

private lemma sum_range_inv_sq_le (N : ℕ) : ∑ i ∈ Finset.range N, ((i : ℝ))⁻¹ ^ 2 ≤ 2 := by
  rcases N with _ | M
  · simp
  · rw [Finset.sum_range_succ']
    have hconv : ∑ i ∈ Finset.range M, (((i + 1 : ℕ) : ℝ))⁻¹ ^ 2 =
        ∑ i ∈ Finset.range M, ((i : ℝ) + 1)⁻¹ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      have hc : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
      rw [hc]
    rw [hconv]
    have h0 : (((0 : ℕ) : ℝ))⁻¹ ^ 2 = 0 := by norm_num
    rw [h0]
    linarith [sum_range_add_one_inv_sq M]

/-- 对数权格点的一致可和性：对任意 `L ∈ ℝ` 与任意 `S : Finset ℕ`，
`Σ_{k ∈ S} (1 + |L - k|)^{-2} ≤ 4`。 -/
theorem lattice_log_weight_le (L : ℝ) (S : Finset ℕ) :
    (∑ k ∈ S, (1 + |L - (k : ℝ)|)⁻¹ ^ 2) ≤ 4 := by
  by_cases hL : L ≤ 0
  · have hterm : ∀ k : ℕ, (1 + |L - (k : ℝ)|)⁻¹ ^ 2 ≤ ((k : ℝ) + 1)⁻¹ ^ 2 := by
      intro k
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have habs : |L - (k : ℝ)| = (k : ℝ) - L := by
        rw [abs_of_nonpos (by linarith)]
        ring
      apply inv_sq_anti (by positivity)
      linarith
    have h1 : ∑ k ∈ S, (1 + |L - (k : ℝ)|)⁻¹ ^ 2 ≤ ∑ k ∈ S, ((k : ℝ) + 1)⁻¹ ^ 2 :=
      Finset.sum_le_sum (fun k _ => hterm k)
    let M := S.sup id
    have hsub : S ⊆ Finset.range (M + 1) := by
      intro k hk
      rw [Finset.mem_range]
      have hkM : k ≤ M := Finset.le_sup (f := id) hk
      omega
    have h2 : ∑ k ∈ S, ((k : ℝ) + 1)⁻¹ ^ 2 ≤
        ∑ k ∈ Finset.range (M + 1), ((k : ℝ) + 1)⁻¹ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
    have h3 := sum_range_succ_inv_sq M
    linarith
  · have hL0 : 0 < L := lt_of_not_ge hL
    let m : ℕ := ⌊L⌋₊
    have hm_le : (m : ℝ) ≤ L := Nat.floor_le hL0.le
    have hm_lt : L < (m : ℝ) + 1 := Nat.lt_floor_add_one L
    have hsplit : ∑ k ∈ S, (1 + |L - (k : ℝ)|)⁻¹ ^ 2 =
        (∑ k ∈ S.filter (fun k => k ≤ m), (1 + |L - (k : ℝ)|)⁻¹ ^ 2) +
        (∑ k ∈ S.filter (fun k => ¬ k ≤ m), (1 + |L - (k : ℝ)|)⁻¹ ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not S (fun k => k ≤ m)
        (fun k => (1 + |L - (k : ℝ)|)⁻¹ ^ 2)).symm
    have hA : ∑ k ∈ S.filter (fun k => k ≤ m), (1 + |L - (k : ℝ)|)⁻¹ ^ 2 ≤ 2 := by
      have hterm : ∀ k ∈ S.filter (fun k => k ≤ m),
          (1 + |L - (k : ℝ)|)⁻¹ ^ 2 ≤ (1 + ((m - k : ℕ) : ℝ))⁻¹ ^ 2 := by
        intro k hk
        have hkm : k ≤ m := (Finset.mem_filter.mp hk).2
        have hkm' : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
        have habs : |L - (k : ℝ)| = L - (k : ℝ) := abs_of_nonneg (by linarith)
        have hcast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hkm
        apply inv_sq_anti (by positivity)
        rw [habs, hcast]
        linarith
      have h1 : ∑ k ∈ S.filter (fun k => k ≤ m), (1 + |L - (k : ℝ)|)⁻¹ ^ 2 ≤
          ∑ k ∈ S.filter (fun k => k ≤ m), (1 + ((m - k : ℕ) : ℝ))⁻¹ ^ 2 :=
        Finset.sum_le_sum hterm
      have hsub : S.filter (fun k => k ≤ m) ⊆ Finset.range (m + 1) := by
        intro k hk
        rw [Finset.mem_range]
        have hkm : k ≤ m := (Finset.mem_filter.mp hk).2
        omega
      have h2 : ∑ k ∈ S.filter (fun k => k ≤ m), (1 + ((m - k : ℕ) : ℝ))⁻¹ ^ 2 ≤
          ∑ k ∈ Finset.range (m + 1), (1 + ((m - k : ℕ) : ℝ))⁻¹ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
      have h3 : ∑ k ∈ Finset.range (m + 1), (1 + ((m - k : ℕ) : ℝ))⁻¹ ^ 2 ≤ 2 := by
        let f : ℕ → ℝ := fun j => (1 + (j : ℝ))⁻¹ ^ 2
        have h4 : ∑ k ∈ Finset.range (m + 1), (1 + ((m - k : ℕ) : ℝ))⁻¹ ^ 2 =
            ∑ k ∈ Finset.range (m + 1), f k :=
          Finset.sum_range_reflect f (m + 1)
        rw [h4]
        have h5 : ∑ k ∈ Finset.range (m + 1), f k =
            ∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1)⁻¹ ^ 2 := by
          apply Finset.sum_congr rfl
          intro k _
          dsimp [f]
          have hc : (1 : ℝ) + (k : ℝ) = (k : ℝ) + 1 := by ring
          rw [hc]
        rw [h5]
        exact sum_range_succ_inv_sq m
      linarith
    have hB : ∑ k ∈ S.filter (fun k => ¬ k ≤ m), (1 + |L - (k : ℝ)|)⁻¹ ^ 2 ≤ 2 := by
      let T := S.filter (fun k => ¬ k ≤ m)
      have hterm : ∀ k ∈ T, (1 + |L - (k : ℝ)|)⁻¹ ^ 2 ≤ ((k - m : ℕ) : ℝ)⁻¹ ^ 2 := by
        intro k hk
        have hkm : m < k := by
          have := (Finset.mem_filter.mp hk).2
          omega
        have hkL : L < (k : ℝ) := by
          have h1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkm
          linarith
        have habs : |L - (k : ℝ)| = (k : ℝ) - L := by
          rw [abs_of_nonpos (by linarith)]
          ring
        have hpos : (0 : ℝ) < ((k - m : ℕ) : ℝ) := by
          have h1 : 0 < k - m := by omega
          exact_mod_cast h1
        have hcast : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub (le_of_lt hkm)
        apply inv_sq_anti hpos
        rw [habs, hcast]
        linarith
      have h1 : ∑ k ∈ T, (1 + |L - (k : ℝ)|)⁻¹ ^ 2 ≤ ∑ k ∈ T, ((k - m : ℕ) : ℝ)⁻¹ ^ 2 :=
        Finset.sum_le_sum hterm
      have hinj : Set.InjOn (fun k : ℕ => k - m) (T : Set ℕ) := by
        intro k₁ hk₁ k₂ hk₂ h
        dsimp at h
        have h1' : m < k₁ := by
          have := (Finset.mem_filter.mp hk₁).2
          omega
        have h2' : m < k₂ := by
          have := (Finset.mem_filter.mp hk₂).2
          omega
        omega
      have h2 : ∑ k ∈ T, ((k - m : ℕ) : ℝ)⁻¹ ^ 2 =
          ∑ i ∈ T.image (fun k => k - m), ((i : ℝ))⁻¹ ^ 2 := by
        rw [Finset.sum_image hinj]
      let U := T.image (fun k => k - m)
      let N := U.sup id
      have hsub : U ⊆ Finset.range (N + 1) := by
        intro i hi
        rw [Finset.mem_range]
        have hiN : i ≤ N := Finset.le_sup (f := id) hi
        omega
      have h3 : ∑ i ∈ U, ((i : ℝ))⁻¹ ^ 2 ≤ ∑ i ∈ Finset.range (N + 1), ((i : ℝ))⁻¹ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
      have h4 := sum_range_inv_sq_le (N + 1)
      linarith
    linarith

/-- 壳指标平移 `|L - x| ↦ |L - ⌊x⌋₋|` 下的权损失至多一个因子 `4`。 -/
private lemma weight_shift {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (h : e ≤ d + 1) :
    (1 + d)⁻¹ ^ 2 ≤ 4 * (1 + e)⁻¹ ^ 2 := by
  have h1 : 1 + e ≤ 2 * (1 + d) := by linarith
  have h2 : (1 + e) ^ 2 ≤ (2 * (1 + d)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (2 * (1 + d)) ^ 2 = 4 * (1 + d) ^ 2 := by ring
  have h5 : (4 * (1 + d) ^ 2)⁻¹ ≤ ((1 + e) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith)
  rw [inv_pow, inv_pow]
  have h6 : (4 * (1 + d) ^ 2)⁻¹ = (1 / 4) * ((1 + d) ^ 2)⁻¹ := by
    rw [mul_inv]
    norm_num
  rw [h6] at h5
  linarith

/-- 有限部分和的一致界：常数与 `N` 和 `L` 都无关。 -/
private lemma partial_sum_le (n : ℕ) {μ : ℕ → ℝ} {A : ℝ}
    (hμ : ∀ j, 0 < μ j) (hmono : Monotone μ) (hA : 0 < A)
    (hWeyl : ∀ (N : ℕ) (x : ℝ), 0 < x →
      ((Finset.range N).filter (fun j => μ j ≤ x)).card ≤ A * (1 + x) ^ (n : ℝ))
    (N : ℕ) (L : ℝ) :
    ∑ j ∈ Finset.range N, (μ j)⁻¹ ^ (n : ℝ) * (1 + |L - Real.log (μ j)|)⁻¹ ^ 2 ≤
      A * 2 ^ (n : ℝ) * (μ 0)⁻¹ ^ (n : ℝ) + 16 * A * 2 ^ (n : ℝ) * Real.exp (n : ℝ) := by
  let G : ℕ → ℝ := fun j => (μ j)⁻¹ ^ (n : ℝ) * (1 + |L - Real.log (μ j)|)⁻¹ ^ 2
  let Tbig := (Finset.range N).filter (fun j => 1 ≤ μ j)
  let Tsmall := (Finset.range N).filter (fun j => ¬ 1 ≤ μ j)
  have hsplit : ∑ j ∈ Finset.range N, G j = ∑ j ∈ Tbig, G j + ∑ j ∈ Tsmall, G j :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun j => 1 ≤ μ j) G).symm
  have hsmall : ∑ j ∈ Tsmall, G j ≤ A * 2 ^ (n : ℝ) * (μ 0)⁻¹ ^ (n : ℝ) := by
    have hterm : ∀ j ∈ Tsmall, G j ≤ (μ 0)⁻¹ ^ (n : ℝ) := by
      intro j hj
      have hμ0 : μ 0 ≤ μ j := hmono (Nat.zero_le j)
      have hinv : (μ j)⁻¹ ≤ (μ 0)⁻¹ := inv_anti₀ (hμ 0) hμ0
      have hrpow : (μ j)⁻¹ ^ (n : ℝ) ≤ (μ 0)⁻¹ ^ (n : ℝ) :=
        Real.rpow_le_rpow (inv_nonneg.mpr (hμ j).le) hinv (Nat.cast_nonneg n)
      have hw0 : 0 ≤ (1 + |L - Real.log (μ j)|)⁻¹ ^ 2 := by
        have h1 : (0 : ℝ) ≤ 1 + |L - Real.log (μ j)| := by
          linarith [abs_nonneg (L - Real.log (μ j))]
        exact pow_nonneg (inv_nonneg.mpr h1) 2
      have hw : (1 + |L - Real.log (μ j)|)⁻¹ ^ 2 ≤ 1 := by
        have h1 : (1 : ℝ) ≤ 1 + |L - Real.log (μ j)| := by
          linarith [abs_nonneg (L - Real.log (μ j))]
        have h2 := inv_sq_anti (by norm_num : (0 : ℝ) < 1) h1
        have h3 : (1 : ℝ)⁻¹ ^ 2 = 1 := by norm_num
        rwa [h3] at h2
      dsimp [G]
      calc (μ j)⁻¹ ^ (n : ℝ) * (1 + |L - Real.log (μ j)|)⁻¹ ^ 2
          ≤ (μ 0)⁻¹ ^ (n : ℝ) * (1 + |L - Real.log (μ j)|)⁻¹ ^ 2 :=
            mul_le_mul_of_nonneg_right hrpow hw0
        _ ≤ (μ 0)⁻¹ ^ (n : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hw (Real.rpow_pos_of_pos (inv_pos.mpr (hμ 0)) _).le
        _ = (μ 0)⁻¹ ^ (n : ℝ) := mul_one _
    have hsum : ∑ j ∈ Tsmall, G j ≤ ∑ _j ∈ Tsmall, (μ 0)⁻¹ ^ (n : ℝ) :=
      Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard : (Tsmall.card : ℝ) ≤ A * 2 ^ (n : ℝ) := by
      have hsub : Tsmall ⊆ (Finset.range N).filter (fun j => μ j ≤ 1) := by
        intro j hj
        rw [Finset.mem_filter]
        refine ⟨(Finset.mem_filter.mp hj).1, ?_⟩
        have := (Finset.mem_filter.mp hj).2
        linarith
      have h1 : Tsmall.card ≤ ((Finset.range N).filter (fun j => μ j ≤ 1)).card :=
        Finset.card_le_card hsub
      have h1' : (Tsmall.card : ℝ) ≤ (((Finset.range N).filter (fun j => μ j ≤ 1)).card : ℝ) := by
        exact_mod_cast h1
      have h2 : (((Finset.range N).filter (fun j => μ j ≤ 1)).card : ℝ) ≤ A * (1 + 1) ^ (n : ℝ) :=
        hWeyl N 1 (by norm_num)
      have h3 : (1 + 1 : ℝ) ^ (n : ℝ) = 2 ^ (n : ℝ) := by norm_num
      rw [h3] at h2
      linarith
    have hpos : (0 : ℝ) ≤ (μ 0)⁻¹ ^ (n : ℝ) :=
      (Real.rpow_pos_of_pos (inv_pos.mpr (hμ 0)) _).le
    calc ∑ j ∈ Tsmall, G j ≤ (Tsmall.card : ℝ) * (μ 0)⁻¹ ^ (n : ℝ) := hsum
      _ ≤ (A * 2 ^ (n : ℝ)) * (μ 0)⁻¹ ^ (n : ℝ) :=
          mul_le_mul_of_nonneg_right hcard hpos
      _ = A * 2 ^ (n : ℝ) * (μ 0)⁻¹ ^ (n : ℝ) := by ring
  have hbig : ∑ j ∈ Tbig, G j ≤ 16 * A * 2 ^ (n : ℝ) * Real.exp (n : ℝ) := by
    let g : ℕ → ℕ := fun j => ⌊Real.log (μ j)⌋₊
    have hfib : ∑ j ∈ Tbig, G j =
        ∑ k ∈ Tbig.image g, ∑ j ∈ Tbig.filter (fun j => g j = k), G j := by
      rw [Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem g hj)]
    rw [hfib]
    have hshell : ∀ k ∈ Tbig.image g,
        ∑ j ∈ Tbig.filter (fun j => g j = k), G j ≤
          4 * (1 + |L - (k : ℝ)|)⁻¹ ^ 2 * (A * 2 ^ (n : ℝ) * Real.exp (n : ℝ)) := by
      intro k _
      let Fk := Tbig.filter (fun j => g j = k)
      have hfiber : ∀ j ∈ Fk,
          (k : ℝ) ≤ Real.log (μ j) ∧ Real.log (μ j) < (k : ℝ) + 1 := by
        intro j hj
        have hj2 : ⌊Real.log (μ j)⌋₊ = k := (Finset.mem_filter.mp hj).2
        have hμj : 1 ≤ μ j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hlog0 : 0 ≤ Real.log (μ j) := Real.log_nonneg hμj
        refine ⟨?_, ?_⟩
        · have h := Nat.floor_le hlog0
          rwa [hj2] at h
        · have h := Nat.lt_floor_add_one (Real.log (μ j))
          rwa [hj2] at h
      have hw : ∀ j ∈ Fk,
          (1 + |L - Real.log (μ j)|)⁻¹ ^ 2 ≤ 4 * (1 + |L - (k : ℝ)|)⁻¹ ^ 2 := by
        intro j hj
        obtain ⟨h1, h2⟩ := hfiber j hj
        have htri : |L - (k : ℝ)| ≤ |L - Real.log (μ j)| + 1 := by
          have h3 : L - (k : ℝ) = (L - Real.log (μ j)) + (Real.log (μ j) - (k : ℝ)) := by ring
          rw [h3]
          have h4 := abs_add_le (L - Real.log (μ j)) (Real.log (μ j) - (k : ℝ))
          have h5 : |Real.log (μ j) - (k : ℝ)| ≤ 1 := by
            rw [abs_of_nonneg (by linarith)]
            linarith
          linarith
        exact weight_shift (abs_nonneg _) (abs_nonneg _) htri
      have hmass : ∑ j ∈ Fk, (μ j)⁻¹ ^ (n : ℝ) ≤
          Real.exp (-(n : ℝ) * (k : ℝ)) * (A * (1 + Real.exp ((k : ℝ) + 1)) ^ (n : ℝ)) := by
        have hterm : ∀ j ∈ Fk, (μ j)⁻¹ ^ (n : ℝ) ≤ Real.exp (-(n : ℝ) * (k : ℝ)) := by
          intro j hj
          obtain ⟨h1, h2⟩ := hfiber j hj
          have h3 : Real.exp (k : ℝ) ≤ μ j := by
            rw [← Real.exp_log (hμ j)]
            exact Real.exp_le_exp.mpr h1
          have h4 : (μ j)⁻¹ ≤ (Real.exp (k : ℝ))⁻¹ := inv_anti₀ (Real.exp_pos _) h3
          have h5 : (μ j)⁻¹ ^ (n : ℝ) ≤ (Real.exp (k : ℝ))⁻¹ ^ (n : ℝ) :=
            Real.rpow_le_rpow (inv_nonneg.mpr (hμ j).le) h4 (Nat.cast_nonneg n)
          have h6 : (Real.exp (k : ℝ))⁻¹ ^ (n : ℝ) = Real.exp (-(n : ℝ) * (k : ℝ)) := by
            rw [Real.rpow_def_of_pos (inv_pos.mpr (Real.exp_pos _)), Real.log_inv, Real.log_exp]
            congr 1
            ring
          linarith
        have hsum : ∑ j ∈ Fk, (μ j)⁻¹ ^ (n : ℝ) ≤
            ∑ _j ∈ Fk, Real.exp (-(n : ℝ) * (k : ℝ)) := Finset.sum_le_sum hterm
        rw [Finset.sum_const, nsmul_eq_mul] at hsum
        have hcard : (Fk.card : ℝ) ≤ A * (1 + Real.exp ((k : ℝ) + 1)) ^ (n : ℝ) := by
          have hsub : Fk ⊆
              (Finset.range N).filter (fun j => μ j ≤ Real.exp ((k : ℝ) + 1)) := by
            intro j hj
            rw [Finset.mem_filter]
            refine ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1, ?_⟩
            obtain ⟨h1, h2⟩ := hfiber j hj
            rw [← Real.exp_log (hμ j)]
            exact Real.exp_le_exp.mpr h2.le
          have h1 : Fk.card ≤
              ((Finset.range N).filter (fun j => μ j ≤ Real.exp ((k : ℝ) + 1))).card :=
            Finset.card_le_card hsub
          have h1' : (Fk.card : ℝ) ≤
              (((Finset.range N).filter (fun j => μ j ≤ Real.exp ((k : ℝ) + 1))).card : ℝ) := by
            exact_mod_cast h1
          have h2 := hWeyl N (Real.exp ((k : ℝ) + 1)) (Real.exp_pos _)
          linarith
        have hepos : (0 : ℝ) ≤ Real.exp (-(n : ℝ) * (k : ℝ)) := (Real.exp_pos _).le
        calc ∑ j ∈ Fk, (μ j)⁻¹ ^ (n : ℝ)
            ≤ (Fk.card : ℝ) * Real.exp (-(n : ℝ) * (k : ℝ)) := hsum
          _ ≤ (A * (1 + Real.exp ((k : ℝ) + 1)) ^ (n : ℝ)) * Real.exp (-(n : ℝ) * (k : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard hepos
          _ = Real.exp (-(n : ℝ) * (k : ℝ)) * (A * (1 + Real.exp ((k : ℝ) + 1)) ^ (n : ℝ)) := by
              ring
      have hexp_bound :
          Real.exp (-(n : ℝ) * (k : ℝ)) * (A * (1 + Real.exp ((k : ℝ) + 1)) ^ (n : ℝ)) ≤
            A * 2 ^ (n : ℝ) * Real.exp (n : ℝ) := by
        have he1 : (1 : ℝ) ≤ Real.exp ((k : ℝ) + 1) := Real.one_le_exp (by positivity)
        have he2 : 1 + Real.exp ((k : ℝ) + 1) ≤ 2 * Real.exp ((k : ℝ) + 1) := by linarith
        have he3 : (1 + Real.exp ((k : ℝ) + 1)) ^ (n : ℝ) ≤
            (2 * Real.exp ((k : ℝ) + 1)) ^ (n : ℝ) :=
          Real.rpow_le_rpow (by positivity) he2 (Nat.cast_nonneg n)
        have he4 : (2 * Real.exp ((k : ℝ) + 1)) ^ (n : ℝ) =
            2 ^ (n : ℝ) * Real.exp (((k : ℝ) + 1) * (n : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le,
            Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        have he5 : Real.exp (-(n : ℝ) * (k : ℝ)) * Real.exp (((k : ℝ) + 1) * (n : ℝ)) =
            Real.exp (n : ℝ) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hA0 : (0 : ℝ) ≤ A := hA.le
        calc Real.exp (-(n : ℝ) * (k : ℝ)) * (A * (1 + Real.exp ((k : ℝ) + 1)) ^ (n : ℝ))
            ≤ Real.exp (-(n : ℝ) * (k : ℝ)) *
                (A * (2 * Real.exp ((k : ℝ) + 1)) ^ (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he3 hA0) (Real.exp_pos _).le
          _ = A * (Real.exp (-(n : ℝ) * (k : ℝ)) *
                (2 ^ (n : ℝ) * Real.exp (((k : ℝ) + 1) * (n : ℝ)))) := by
              rw [he4]; ring
          _ = A * (2 ^ (n : ℝ) * (Real.exp (-(n : ℝ) * (k : ℝ)) *
                Real.exp (((k : ℝ) + 1) * (n : ℝ)))) := by ring
          _ = A * (2 ^ (n : ℝ) * Real.exp (n : ℝ)) := by rw [he5]
          _ = A * 2 ^ (n : ℝ) * Real.exp (n : ℝ) := by ring
      have hwpos : (0 : ℝ) ≤ 4 * (1 + |L - (k : ℝ)|)⁻¹ ^ 2 := by
        have h1 : (0 : ℝ) ≤ 1 + |L - (k : ℝ)| := by linarith [abs_nonneg (L - (k : ℝ))]
        exact mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.mpr h1) 2)
      have h1 : ∑ j ∈ Fk, G j ≤
          ∑ j ∈ Fk, 4 * (1 + |L - (k : ℝ)|)⁻¹ ^ 2 * (μ j)⁻¹ ^ (n : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        dsimp [G]
        calc (μ j)⁻¹ ^ (n : ℝ) * (1 + |L - Real.log (μ j)|)⁻¹ ^ 2
            ≤ (μ j)⁻¹ ^ (n : ℝ) * (4 * (1 + |L - (k : ℝ)|)⁻¹ ^ 2) :=
              mul_le_mul_of_nonneg_left (hw j hj)
                (Real.rpow_pos_of_pos (inv_pos.mpr (hμ j)) _).le
          _ = 4 * (1 + |L - (k : ℝ)|)⁻¹ ^ 2 * (μ j)⁻¹ ^ (n : ℝ) := by ring
      have h2 : ∑ j ∈ Fk, 4 * (1 + |L - (k : ℝ)|)⁻¹ ^ 2 * (μ j)⁻¹ ^ (n : ℝ) =
          4 * (1 + |L - (k : ℝ)|)⁻¹ ^ 2 * ∑ j ∈ Fk, (μ j)⁻¹ ^ (n : ℝ) := by
        rw [← Finset.mul_sum]
      rw [h2] at h1
      calc ∑ j ∈ Fk, G j
          ≤ 4 * (1 + |L - (k : ℝ)|)⁻¹ ^ 2 * ∑ j ∈ Fk, (μ j)⁻¹ ^ (n : ℝ) := h1
        _ ≤ 4 * (1 + |L - (k : ℝ)|)⁻¹ ^ 2 *
              (Real.exp (-(n : ℝ) * (k : ℝ)) * (A * (1 + Real.exp ((k : ℝ) + 1)) ^ (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hmass hwpos
        _ ≤ 4 * (1 + |L - (k : ℝ)|)⁻¹ ^ 2 * (A * 2 ^ (n : ℝ) * Real.exp (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_bound hwpos
    calc ∑ k ∈ Tbig.image g, ∑ j ∈ Tbig.filter (fun j => g j = k), G j
        ≤ ∑ k ∈ Tbig.image g,
            4 * (1 + |L - (k : ℝ)|)⁻¹ ^ 2 * (A * 2 ^ (n : ℝ) * Real.exp (n : ℝ)) :=
          Finset.sum_le_sum hshell
      _ = (4 * (A * 2 ^ (n : ℝ) * Real.exp (n : ℝ))) *
            ∑ k ∈ Tbig.image g, (1 + |L - (k : ℝ)|)⁻¹ ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
      _ ≤ (4 * (A * 2 ^ (n : ℝ) * Real.exp (n : ℝ))) * 4 :=
          mul_le_mul_of_nonneg_left (lattice_log_weight_le L (Tbig.image g)) (by positivity)
      _ = 16 * A * 2 ^ (n : ℝ) * Real.exp (n : ℝ) := by ring
  calc ∑ j ∈ Finset.range N, G j = ∑ j ∈ Tbig, G j + ∑ j ∈ Tsmall, G j := hsplit
    _ ≤ 16 * A * 2 ^ (n : ℝ) * Real.exp (n : ℝ) + A * 2 ^ (n : ℝ) * (μ 0)⁻¹ ^ (n : ℝ) :=
        add_le_add hbig hsmall
    _ = A * 2 ^ (n : ℝ) * (μ 0)⁻¹ ^ (n : ℝ) + 16 * A * 2 ^ (n : ℝ) * Real.exp (n : ℝ) := by ring

/-- Weyl 计数上界下的对数权壳层求和：常数与 `L` 无关。 -/
theorem shell_sum_uniform (n : ℕ) {μ : ℕ → ℝ} {A : ℝ}
    (hμ : ∀ j, 0 < μ j) (hmono : Monotone μ) (hA : 0 < A)
    (hWeyl : ∀ (N : ℕ) (x : ℝ), 0 < x →
      ((Finset.range N).filter (fun j => μ j ≤ x)).card ≤ A * (1 + x) ^ (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ,
      Summable (fun j : ℕ => (μ j)⁻¹ ^ (n : ℝ) * (1 + |L - Real.log (μ j)|)⁻¹ ^ 2) ∧
        (∑' j : ℕ, (μ j)⁻¹ ^ (n : ℝ) * (1 + |L - Real.log (μ j)|)⁻¹ ^ 2) ≤ C := by
  refine ⟨A * 2 ^ (n : ℝ) * (μ 0)⁻¹ ^ (n : ℝ) + 16 * A * 2 ^ (n : ℝ) * Real.exp (n : ℝ),
    ?_, ?_⟩
  · have h1 : 0 < A * 2 ^ (n : ℝ) := mul_pos hA (by positivity)
    have h2 : 0 < (μ 0)⁻¹ ^ (n : ℝ) := Real.rpow_pos_of_pos (inv_pos.mpr (hμ 0)) _
    have h3 : 0 < 16 * A * 2 ^ (n : ℝ) := by positivity
    have h4 : 0 < Real.exp (n : ℝ) := Real.exp_pos _
    have h5 : 0 < A * 2 ^ (n : ℝ) * (μ 0)⁻¹ ^ (n : ℝ) := mul_pos h1 h2
    have h6 : 0 < 16 * A * 2 ^ (n : ℝ) * Real.exp (n : ℝ) := mul_pos h3 h4
    linarith
  · intro L
    have hnn : ∀ j : ℕ, 0 ≤ (μ j)⁻¹ ^ (n : ℝ) * (1 + |L - Real.log (μ j)|)⁻¹ ^ 2 := by
      intro j
      have h1 : 0 ≤ (μ j)⁻¹ ^ (n : ℝ) := (Real.rpow_pos_of_pos (inv_pos.mpr (hμ j)) _).le
      have h2 : 0 ≤ (1 + |L - Real.log (μ j)|)⁻¹ ^ 2 := by
        have h3 : (0 : ℝ) ≤ 1 + |L - Real.log (μ j)| := by
          linarith [abs_nonneg (L - Real.log (μ j))]
        exact pow_nonneg (inv_nonneg.mpr h3) 2
      exact mul_nonneg h1 h2
    have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range N,
        (μ j)⁻¹ ^ (n : ℝ) * (1 + |L - Real.log (μ j)|)⁻¹ ^ 2 ≤
        A * 2 ^ (n : ℝ) * (μ 0)⁻¹ ^ (n : ℝ) + 16 * A * 2 ^ (n : ℝ) * Real.exp (n : ℝ) :=
      fun N => partial_sum_le n hμ hmono hA hWeyl N L
    exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

#print axioms lattice_log_weight_le
#print axioms shell_sum_uniform

end ShellSum
