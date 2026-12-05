import Mathlib

open Complex Real MeasureTheory Set
open scoped Topology

set_option maxHeartbeats 800000

namespace RouteA

/-!
# 路线 A 的解析核心（论文 §3.3–3.4）

论文的主定理是：对闭黎曼流形与 `0 < δ < 1`，存在 `C = C(M,g,δ) > 0` 使

`|ζ(Δ_g; n/2 - δ + i y)| ≤ C (1 + |y|)^{2δ}`，`y ∈ ℝ`。

其证明（路线 A）把 `ζ` 写成频率变量 `z = 2s` 下的 `Z = Z₀ + Z₁`，其中

* `Z₁` 用 LPS 的对角余项估计：`‖Z₁(t+iv)‖ ≤ C_t ⟨v⟩^{n-t}`，`t < n`；
* `Z₀` 用 Li–Strohmaier 的磨光密度展开，分部积分后得到（论文 (A.6)）

  `Z₀(z) = A₀/(z-n) + c^{-z} N₀(c) + ∫_c^1 μ^{-z} D(μ) dμ + ∫_1^∞ μ^{-z} E₂(μ) dμ`，

  其中 `D = ρ*N'` 是磨光谱密度，`E₂(μ) = D(μ) - A₀ μ^{n-1}`，`|E₂(μ)| ≤ C₂ μ^{n-3}`。

本文件把 (A.6) 的**逐项估计**和**最终组装**形式化，并核对论文给出的具体常数
`|A₀|/(2δ)` 与 `C₂/(2(1-δ))`。取 `t = n - 2δ`，`v = 2y`，得指数恰为 `2δ`。

未形式化的输入（文献结果）：LPS 的 (A.2) 与 Li–Strohmaier 的 (A.4)，
以及 `ζ` 的亚纯延拓与 (A.6) 的分部积分推导。它们在定理中作为假设出现。
-/

/-! ### 0. 竖直线上的位置：极点与收敛阈值 -/

/-- `t = n - 2δ` 落在 `(n-2, n)` 内：既满足 LPS 估计的 `t < n`，
也满足磨光余项积分的 `t > n - 2`。 -/
theorem t_mem_Ioo (n : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (n : ℝ) - 2 * δ ∈ Set.Ioo ((n : ℝ) - 2) (n : ℝ) := by
  refine ⟨by linarith, by linarith⟩

/-- 竖直线 `Re s = n/2 - δ` 不经过任何可能极点 `n/2 - j`（`j ∈ ℕ`），
因此 `ζ` 在该线上全纯，可把大 `|y|` 的界延拓到全直线。 -/
theorem no_pole_on_line (n : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (j : ℕ) :
    (n : ℝ) / 2 - δ ≠ (n : ℝ) / 2 - (j : ℝ) := by
  intro h
  have hj : (j : ℝ) = δ := by linarith
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp at hj; linarith
  · have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjpos
    linarith

/-! ### 1. 极点项 `A₀/(z - n)` -/

/-- 论文的 `|A₀/(z-n)| ≤ |A₀|/(2δ)`：`z = n - 2δ + iv` 时 `|z - n| ≥ 2δ`。 -/
theorem norm_pole_term_le (n : ℕ) (δ : ℝ) (hδ : 0 < δ) (A₀ : ℝ) (v : ℝ) :
    ‖(A₀ : ℂ) / (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I - (n : ℂ))‖ ≤
      |A₀| / (2 * δ) := by
  have hsub : (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I - (n : ℂ)) =
      ((-2 * δ : ℝ) : ℂ) + (v : ℂ) * Complex.I := by
    push_cast; ring
  rw [hsub, norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hre : 2 * δ ≤ ‖((-2 * δ : ℝ) : ℂ) + (v : ℂ) * Complex.I‖ := by
    have h1 := Complex.abs_re_le_norm (((-2 * δ : ℝ) : ℂ) + (v : ℂ) * Complex.I)
    have h2 : (((-2 * δ : ℝ) : ℂ) + (v : ℂ) * Complex.I).re = -2 * δ := by simp
    rw [h2] at h1
    have h3 : |(-2 * δ : ℝ)| = 2 * δ := by
      have h4 : (-2 * δ : ℝ) = -(2 * δ) := by ring
      rw [h4, abs_neg, abs_of_pos (by linarith : 0 < 2 * δ)]
    linarith
  exact div_le_div_of_nonneg_left (abs_nonneg A₀) (by linarith) hre

/-! ### 2. 下端项 `c^{-z} N₀(c)` -/

/-- `|c^{-z}| = c^{-t}`（`c > 0`，`z = t + iv`）：下端项在固定竖直线上有界。 -/
theorem norm_cpow_neg (c t v : ℝ) (hc : 0 < c) :
    ‖(c : ℂ) ^ (-((t : ℝ) + (v : ℂ) * Complex.I))‖ = c ^ (-t) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hc]
  simp

/-! ### 3. 紧区间项 `∫_c^1 μ^{-z} D(μ) dμ` -/

private lemma rpow_neg_anti {x y t : ℝ} (hx : 0 < x) (hxy : x ≤ y) (ht : 0 ≤ t) :
    y ^ (-t) ≤ x ^ (-t) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [Real.rpow_neg hy.le, Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx t) (Real.rpow_le_rpow hx.le hxy ht)

/-- 磨光密度 `D` 在 `[c,1]` 上有界时，紧区间项在固定竖直线上有界。
论文用 `‖D‖_{L^∞[c,1]} ∫_c^1 μ^{-t} dμ`；这里给出一个显式有限上界
`Bd (1-c) (c^{-t} + 1)`。 -/
theorem norm_interval_term_le {c t v Bd : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (D : ℝ → ℂ) (hD : ∀ μ ∈ Set.Icc c 1, ‖D μ‖ ≤ Bd) :
    ‖∫ μ in c..1, (μ : ℂ) ^ (-((t : ℝ) + (v : ℂ) * Complex.I)) * D μ‖ ≤
      Bd * (1 - c) * (c ^ (-t) + 1) := by
  have hcpow : 0 < c ^ (-t) := Real.rpow_pos_of_pos hc _
  have hmajor : ∀ μ ∈ Set.Icc c 1, μ ^ (-t) ≤ c ^ (-t) + 1 := by
    intro μ hμ
    rcases le_or_gt 0 t with ht | ht
    · have h1 := rpow_neg_anti hc hμ.1 ht
      linarith
    · have hμ1 : μ ^ (-t) ≤ 1 := by
        have h1 : μ ^ (-t) ≤ (1 : ℝ) ^ (-t) :=
          Real.rpow_le_rpow (by linarith [hμ.1]) hμ.2 (by linarith)
        rwa [Real.one_rpow] at h1
      linarith
  have hkey : ∀ μ ∈ Set.Ioc c 1,
      ‖(μ : ℂ) ^ (-((t : ℝ) + (v : ℂ) * Complex.I)) * D μ‖ ≤ Bd * (c ^ (-t) + 1) := by
    intro μ hμ
    obtain ⟨hμc, hμ1⟩ := hμ
    have hμ0 : 0 < μ := lt_of_lt_of_le hc hμc.le
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hμ0]
    have hre : (-((t : ℝ) + (v : ℂ) * Complex.I)).re = -t := by simp
    rw [hre]
    have hDμ : ‖D μ‖ ≤ Bd := hD μ ⟨hμc.le, hμ1⟩
    have hmaj : μ ^ (-t) ≤ c ^ (-t) + 1 := hmajor μ ⟨hμc.le, hμ1⟩
    calc μ ^ (-t) * ‖D μ‖
        ≤ (c ^ (-t) + 1) * Bd := by
          refine mul_le_mul hmaj hDμ (norm_nonneg _) ?_
          linarith
      _ = Bd * (c ^ (-t) + 1) := by ring
  have hint2 : IntervalIntegrable (fun _ : ℝ => Bd * (c ^ (-t) + 1)) volume c 1 :=
    intervalIntegrable_const
  have hle : ‖∫ μ in c..1, (μ : ℂ) ^ (-((t : ℝ) + (v : ℂ) * Complex.I)) * D μ‖ ≤
      ∫ μ in c..1, Bd * (c ^ (-t) + 1) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hc1 ?_ hint2
    exact Filter.Eventually.of_forall (fun μ hμ => hkey μ hμ)
  calc ‖∫ μ in c..1, (μ : ℂ) ^ (-((t : ℝ) + (v : ℂ) * Complex.I)) * D μ‖
      ≤ ∫ μ in c..1, Bd * (c ^ (-t) + 1) := hle
    _ = Bd * (c ^ (-t) + 1) * (1 - c) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ = Bd * (1 - c) * (c ^ (-t) + 1) := by ring

/-! ### 4. 尾项 `∫_1^∞ μ^{-z} E₂(μ) dμ` -/

/-- 论文的 `|∫_1^∞ μ^{-z} E₂(μ) dμ| ≤ C₂/(t - n + 2)`，在 `t = n - 2δ` 处
即 `C₂/(2(1-δ))`。这一步同时核对了 `E₂(μ) = O(μ^{n-3})` 的可积阈值 `t > n-2`。 -/
theorem norm_tail_term_le (n : ℕ) (δ : ℝ) (hδ1 : δ < 1) {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (E₂ : ℝ → ℂ) (hE₂ : ∀ μ ∈ Set.Ioi (1 : ℝ), ‖E₂ μ‖ ≤ C₂ * μ ^ ((n : ℝ) - 3)) (v : ℝ) :
    ‖∫ μ in Set.Ioi (1 : ℝ),
        (μ : ℂ) ^ (-(((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I)) * E₂ μ‖ ≤
      C₂ / (2 * (1 - δ)) := by
  let t : ℝ := (n : ℝ) - 2 * δ
  let a : ℝ := (n : ℝ) - 3 - t
  have ha : a < -1 := by dsimp [a, t]; linarith
  have hkey : ∀ μ ∈ Set.Ioi (1 : ℝ),
      ‖(μ : ℂ) ^ (-((t : ℝ) + (v : ℂ) * Complex.I)) * E₂ μ‖ ≤ C₂ * μ ^ a := by
    intro μ hμ
    have hμ1 : 1 < μ := hμ
    have hμ0 : 0 < μ := zero_lt_one.trans hμ1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hμ0]
    have hre : (-((t : ℝ) + (v : ℂ) * Complex.I)).re = -t := by simp
    rw [hre]
    calc μ ^ (-t) * ‖E₂ μ‖
        ≤ μ ^ (-t) * (C₂ * μ ^ ((n : ℝ) - 3)) :=
          mul_le_mul_of_nonneg_left (hE₂ μ hμ) (Real.rpow_nonneg hμ0.le _)
      _ = C₂ * (μ ^ (-t) * μ ^ ((n : ℝ) - 3)) := by ring
      _ = C₂ * μ ^ a := by
          rw [← Real.rpow_add hμ0]
          have : -t + ((n : ℝ) - 3) = a := by dsimp [a]; ring
          rw [this]
  have hg : Integrable (fun μ : ℝ => C₂ * μ ^ a) (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt ha zero_lt_one).const_mul C₂
  have hle : ‖∫ μ in Set.Ioi (1 : ℝ),
        (μ : ℂ) ^ (-((t : ℝ) + (v : ℂ) * Complex.I)) * E₂ μ‖ ≤
      ∫ μ in Set.Ioi (1 : ℝ), C₂ * μ ^ a := by
    refine MeasureTheory.norm_integral_le_of_norm_le hg ?_
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with μ hμ
    exact hkey μ hμ
  calc ‖∫ μ in Set.Ioi (1 : ℝ), (μ : ℂ) ^ (-((t : ℝ) + (v : ℂ) * Complex.I)) * E₂ μ‖
      ≤ ∫ μ in Set.Ioi (1 : ℝ), C₂ * μ ^ a := hle
    _ = C₂ * ∫ μ in Set.Ioi (1 : ℝ), μ ^ a := by rw [MeasureTheory.integral_const_mul]
    _ = C₂ * (-(1 : ℝ) ^ (a + 1) / (a + 1)) := by
        rw [integral_Ioi_rpow_of_lt ha zero_lt_one]
    _ = C₂ / (2 * (1 - δ)) := by
        have ha1 : a + 1 = -(2 * (1 - δ)) := by dsimp [a, t]; ring
        rw [Real.one_rpow, ha1]
        have hne : 2 * (1 - δ) ≠ 0 := by linarith
        field_simp

/-! ### 5. 组装：Lemma Z₀ + Lemma Z₁ ⟹ 主定理的显式界 -/

/-- **路线 A 的主定理（显式指数 `2δ`）。**

输入是论文 §3.2–3.3 的三个结论：
* `hZ₁`：LPS 对角余项的全局界 `‖Z₁(t+iv)‖ ≤ B₁⟨v⟩^{n-t}`，取 `t = n-2δ` 即 `⟨v⟩^{2δ}`；
* `hZ₀`：磨光部分的亚纯表达式 (A.6)；
* `hD`、`hE₂`：磨光密度在 `[c,1]` 上有界，以及 Li–Strohmaier 余项 `E₂ = O(μ^{n-3})`。

输出与论文 Theorem 1.1 完全一致：`‖ζ(n/2-δ+iy)‖ ≤ C (1+|y|)^{2δ}`，`∀ y ∈ ℝ`。 -/
theorem routeA_growth
    (n : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ζ Z Z₀ Z₁ : ℂ → ℂ) (c A₀ Nc Bd C₂ B₁ : ℝ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hBd : 0 ≤ Bd) (hC₂ : 0 ≤ C₂) (hB₁ : 0 ≤ B₁)
    (D E₂ : ℝ → ℂ)
    (hEq : ∀ y : ℝ, ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I) =
      Z (((n : ℝ) - 2 * δ : ℝ) + ((2 * y : ℝ) : ℂ) * Complex.I))
    (hZ : ∀ v : ℝ, Z (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I) =
      Z₀ (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I) +
      Z₁ (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I))
    (hZ₁ : ∀ v : ℝ, ‖Z₁ (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I)‖ ≤
      B₁ * (1 + v ^ 2) ^ δ)
    (hZ₀ : ∀ v : ℝ, Z₀ (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I) =
      (A₀ : ℂ) / (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I - (n : ℂ)) +
      (c : ℂ) ^ (-(((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I)) * (Nc : ℂ) +
      (∫ μ in c..1, (μ : ℂ) ^ (-(((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I)) * D μ) +
      (∫ μ in Set.Ioi (1 : ℝ),
        (μ : ℂ) ^ (-(((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I)) * E₂ μ))
    (hD : ∀ μ ∈ Set.Icc c 1, ‖D μ‖ ≤ Bd)
    (hE₂ : ∀ μ ∈ Set.Ioi (1 : ℝ), ‖E₂ μ‖ ≤ C₂ * μ ^ ((n : ℝ) - 3)) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ,
      ‖ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I)‖ ≤ C * (1 + |y|) ^ (2 * δ) := by
  let t : ℝ := (n : ℝ) - 2 * δ
  let K : ℝ := |A₀| / (2 * δ) + c ^ (-t) * |Nc| + Bd * (1 - c) * (c ^ (-t) + 1) +
    C₂ / (2 * (1 - δ)) + B₁ * 4 ^ δ
  have hcpow : 0 < c ^ (-t) := Real.rpow_pos_of_pos hc0 _
  have hconst0 : 0 ≤ |A₀| / (2 * δ) + c ^ (-t) * |Nc| + Bd * (1 - c) * (c ^ (-t) + 1) +
      C₂ / (2 * (1 - δ)) := by
    have h1 : 0 ≤ |A₀| / (2 * δ) := div_nonneg (abs_nonneg A₀) (by linarith)
    have h2 : 0 ≤ c ^ (-t) * |Nc| := mul_nonneg hcpow.le (abs_nonneg _)
    have h3 : 0 ≤ Bd * (1 - c) * (c ^ (-t) + 1) :=
      mul_nonneg (mul_nonneg hBd (by linarith)) (by linarith)
    have h4 : 0 ≤ C₂ / (2 * (1 - δ)) := div_nonneg hC₂ (by linarith)
    linarith
  have hK0 : 0 ≤ K := by
    have h5 : 0 ≤ B₁ * 4 ^ δ := mul_nonneg hB₁ (Real.rpow_nonneg (by norm_num) δ)
    dsimp [K]; linarith
  refine ⟨K + 1, by linarith, fun y => ?_⟩
  let z : ℂ := ((n : ℝ) - 2 * δ : ℝ) + ((2 * y : ℝ) : ℂ) * Complex.I
  -- 把三条假设实例化到 `z` 上（定义相等，故可直接 `have`）
  have hZ₁z : ‖Z₁ z‖ ≤ B₁ * (1 + (2 * y) ^ 2) ^ δ := hZ₁ (2 * y)
  have hZ₀z : Z₀ z =
      (A₀ : ℂ) / (z - (n : ℂ)) + (c : ℂ) ^ (-z) * (Nc : ℂ) +
      (∫ μ in c..1, (μ : ℂ) ^ (-z) * D μ) +
      (∫ μ in Set.Ioi (1 : ℝ), (μ : ℂ) ^ (-z) * E₂ μ) := hZ₀ (2 * y)
  have hZz : Z z = Z₀ z + Z₁ z := hZ (2 * y)
  have hpole : ‖(A₀ : ℂ) / (z - (n : ℂ))‖ ≤ |A₀| / (2 * δ) :=
    norm_pole_term_le n δ hδ0 A₀ (2 * y)
  have hlow : ‖(c : ℂ) ^ (-z) * (Nc : ℂ)‖ ≤ c ^ (-t) * |Nc| := by
    have h1 : ‖(c : ℂ) ^ (-z)‖ = c ^ (-t) := norm_cpow_neg c t (2 * y) hc0
    have h2 : ‖(Nc : ℂ)‖ = |Nc| := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, h1, h2]
  have hint : ‖∫ μ in c..1, (μ : ℂ) ^ (-z) * D μ‖ ≤ Bd * (1 - c) * (c ^ (-t) + 1) :=
    norm_interval_term_le hc0 hc1 D hD (t := t) (v := 2 * y)
  have htail : ‖∫ μ in Set.Ioi (1 : ℝ), (μ : ℂ) ^ (-z) * E₂ μ‖ ≤ C₂ / (2 * (1 - δ)) :=
    norm_tail_term_le n δ hδ1 hC₂ E₂ hE₂ (2 * y)
  -- 振荡部分：⟨2y⟩^{2δ} = (1+4y²)^δ ≤ 4^δ (1+|y|)^{2δ}
  have h1 : ‖Z₁ z‖ ≤ B₁ * 4 ^ δ * (1 + |y|) ^ (2 * δ) := by
    have hv : (1 + (2 * y) ^ 2) ^ δ ≤ 4 ^ δ * (1 + |y|) ^ (2 * δ) := by
      have hy1 : 1 + (2 * y) ^ 2 ≤ 4 * (1 + y ^ 2) := by nlinarith
      have hy2 : 1 + y ^ 2 ≤ (1 + |y|) ^ (2 : ℝ) := by
        have hsq : (1 + |y|) ^ (2 : ℝ) = 1 + 2 * |y| + |y| ^ 2 := by
          rw [Real.rpow_two]; ring
        rw [hsq, sq_abs]
        linarith [abs_nonneg y]
      calc (1 + (2 * y) ^ 2) ^ δ ≤ (4 * (1 + y ^ 2)) ^ δ :=
            Real.rpow_le_rpow (by positivity) hy1 hδ0.le
        _ = 4 ^ δ * (1 + y ^ 2) ^ δ :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 4 ^ δ * ((1 + |y|) ^ (2 : ℝ)) ^ δ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hy2 hδ0.le)
              (Real.rpow_nonneg (by norm_num) δ)
        _ = 4 ^ δ * (1 + |y|) ^ (2 * δ) := by rw [← Real.rpow_mul (by positivity)]
    calc ‖Z₁ z‖ ≤ B₁ * (1 + (2 * y) ^ 2) ^ δ := hZ₁z
      _ ≤ B₁ * (4 ^ δ * (1 + |y|) ^ (2 * δ)) :=
          mul_le_mul_of_nonneg_left hv hB₁
      _ = B₁ * 4 ^ δ * (1 + |y|) ^ (2 * δ) := by ring
  -- 磨光部分：逐项估计 (A.6)
  have h0 : ‖Z₀ z‖ ≤ |A₀| / (2 * δ) + c ^ (-t) * |Nc| +
      Bd * (1 - c) * (c ^ (-t) + 1) + C₂ / (2 * (1 - δ)) := by
    rw [hZ₀z]
    have hA := norm_add_le
      ((A₀ : ℂ) / (z - (n : ℂ)) + (c : ℂ) ^ (-z) * (Nc : ℂ) +
        (∫ μ in c..1, (μ : ℂ) ^ (-z) * D μ))
      (∫ μ in Set.Ioi (1 : ℝ), (μ : ℂ) ^ (-z) * E₂ μ)
    have hB := norm_add_le
      ((A₀ : ℂ) / (z - (n : ℂ)) + (c : ℂ) ^ (-z) * (Nc : ℂ))
      (∫ μ in c..1, (μ : ℂ) ^ (-z) * D μ)
    have hC := norm_add_le ((A₀ : ℂ) / (z - (n : ℂ))) ((c : ℂ) ^ (-z) * (Nc : ℂ))
    linarith [hpole, hlow, hint, htail]
  -- 合并，并把常数项吸收进 (1+|y|)^{2δ}
  have hone : 1 ≤ (1 + |y|) ^ (2 * δ) :=
    Real.one_le_rpow (by linarith [abs_nonneg y]) (by linarith)
  have hZy : ‖Z z‖ ≤ K * (1 + |y|) ^ (2 * δ) := by
    rw [hZz]
    have hsum : ‖Z₀ z + Z₁ z‖ ≤ ‖Z₀ z‖ + ‖Z₁ z‖ := norm_add_le _ _
    have habs : |A₀| / (2 * δ) + c ^ (-t) * |Nc| + Bd * (1 - c) * (c ^ (-t) + 1) +
        C₂ / (2 * (1 - δ)) ≤
        (|A₀| / (2 * δ) + c ^ (-t) * |Nc| + Bd * (1 - c) * (c ^ (-t) + 1) +
        C₂ / (2 * (1 - δ))) * (1 + |y|) ^ (2 * δ) := by
      calc |A₀| / (2 * δ) + c ^ (-t) * |Nc| + Bd * (1 - c) * (c ^ (-t) + 1) +
            C₂ / (2 * (1 - δ))
          = (|A₀| / (2 * δ) + c ^ (-t) * |Nc| + Bd * (1 - c) * (c ^ (-t) + 1) +
            C₂ / (2 * (1 - δ))) * 1 := (mul_one _).symm
        _ ≤ (|A₀| / (2 * δ) + c ^ (-t) * |Nc| + Bd * (1 - c) * (c ^ (-t) + 1) +
            C₂ / (2 * (1 - δ))) * (1 + |y|) ^ (2 * δ) :=
            mul_le_mul_of_nonneg_left hone hconst0
    calc ‖Z₀ z + Z₁ z‖ ≤ ‖Z₀ z‖ + ‖Z₁ z‖ := hsum
      _ ≤ (|A₀| / (2 * δ) + c ^ (-t) * |Nc| + Bd * (1 - c) * (c ^ (-t) + 1) +
            C₂ / (2 * (1 - δ))) + B₁ * 4 ^ δ * (1 + |y|) ^ (2 * δ) := by linarith
      _ ≤ (|A₀| / (2 * δ) + c ^ (-t) * |Nc| + Bd * (1 - c) * (c ^ (-t) + 1) +
            C₂ / (2 * (1 - δ))) * (1 + |y|) ^ (2 * δ) +
            B₁ * 4 ^ δ * (1 + |y|) ^ (2 * δ) := add_le_add habs le_rfl
      _ = K * (1 + |y|) ^ (2 * δ) := by dsimp [K]; ring
  have hζ : ‖ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I)‖ = ‖Z z‖ := by
    rw [hEq y]
  rw [hζ]
  calc ‖Z z‖ ≤ K * (1 + |y|) ^ (2 * δ) := hZy
    _ ≤ (K + 1) * (1 + |y|) ^ (2 * δ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) (2 * δ))
        linarith

/-- 原题形式：`ζ(n/2-δ+iy) = O(|y|^{2δ})`（`|y| → ∞`，即 `cocompact` 滤子）。 -/
theorem routeA_isBigO
    (n : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ζ Z Z₀ Z₁ : ℂ → ℂ) (c A₀ Nc Bd C₂ B₁ : ℝ)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hBd : 0 ≤ Bd) (hC₂ : 0 ≤ C₂) (hB₁ : 0 ≤ B₁)
    (D E₂ : ℝ → ℂ)
    (hEq : ∀ y : ℝ, ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I) =
      Z (((n : ℝ) - 2 * δ : ℝ) + ((2 * y : ℝ) : ℂ) * Complex.I))
    (hZ : ∀ v : ℝ, Z (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I) =
      Z₀ (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I) +
      Z₁ (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I))
    (hZ₁ : ∀ v : ℝ, ‖Z₁ (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I)‖ ≤
      B₁ * (1 + v ^ 2) ^ δ)
    (hZ₀ : ∀ v : ℝ, Z₀ (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I) =
      (A₀ : ℂ) / (((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I - (n : ℂ)) +
      (c : ℂ) ^ (-(((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I)) * (Nc : ℂ) +
      (∫ μ in c..1, (μ : ℂ) ^ (-(((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I)) * D μ) +
      (∫ μ in Set.Ioi (1 : ℝ),
        (μ : ℂ) ^ (-(((n : ℝ) - 2 * δ : ℝ) + (v : ℂ) * Complex.I)) * E₂ μ))
    (hD : ∀ μ ∈ Set.Icc c 1, ‖D μ‖ ≤ Bd)
    (hE₂ : ∀ μ ∈ Set.Ioi (1 : ℝ), ‖E₂ μ‖ ≤ C₂ * μ ^ ((n : ℝ) - 3)) :
    (fun y : ℝ => ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I))
      =O[Filter.cocompact ℝ] (fun y : ℝ => (|y| : ℝ) ^ (2 * δ)) := by
  obtain ⟨C, hC, hb⟩ := routeA_growth n δ hδ0 hδ1 ζ Z Z₀ Z₁ c A₀ Nc Bd C₂ B₁
    hc0 hc1 hBd hC₂ hB₁ D E₂ hEq hZ hZ₁ hZ₀ hD hE₂
  refine Asymptotics.IsBigO.of_bound (C * 2 ^ (2 * δ)) ?_
  filter_upwards [isCompact_Icc.compl_mem_cocompact (s := Set.Icc (-1 : ℝ) 1)] with y hy
  have hy1 : 1 ≤ |y| := by
    by_contra! h
    exact hy ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
  have hle : (1 + |y|) ^ (2 * δ) ≤ 2 ^ (2 * δ) * |y| ^ (2 * δ) := by
    have h1 : 1 + |y| ≤ 2 * |y| := by linarith
    calc (1 + |y|) ^ (2 * δ) ≤ (2 * |y|) ^ (2 * δ) :=
          Real.rpow_le_rpow (by positivity) h1 (by linarith)
      _ = 2 ^ (2 * δ) * |y| ^ (2 * δ) := Real.mul_rpow (by norm_num) (abs_nonneg y)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
  calc ‖ζ (((n : ℝ) / 2 - δ : ℝ) + (y : ℂ) * Complex.I)‖
      ≤ C * (1 + |y|) ^ (2 * δ) := hb y
    _ ≤ C * (2 ^ (2 * δ) * |y| ^ (2 * δ)) := mul_le_mul_of_nonneg_left hle hC.le
    _ = C * 2 ^ (2 * δ) * |y| ^ (2 * δ) := by ring

#print axioms routeA_growth
#print axioms routeA_isBigO
#print axioms norm_pole_term_le
#print axioms norm_tail_term_le
#print axioms norm_interval_term_le
#print axioms t_mem_Ioo
#print axioms no_pole_on_line

end RouteA
