import Mathlib

open Real

namespace RouteBParams

/-!
# 路线 B 的参数与指数算术（论文 §B.1、§B.3，核验点 B10）

论文取
* `α = n/2`，`k = ⌊α⌋ + 1`，`L = 2k + ⌈α⌉`；
* 近端余项 `R₀(z) = K(z) - a₀ z^{-α}`，界 `|R₀(re^{iθ})| ≤ C c^{-(L+1)} r^{1-α}`；
* 竖直线估计 `|ζ(σ+iy)| ≤ C |y|^{L + 3/2 - σ}`，`σ = α - δ`。

本文件核对使这些论断成立所需的**全部算术条件**：
1. `k > α`，因此 `(1+Δ)^{-k}` 是迹类算子（`k` 必须严格大于 `α = n/2`）；
2. `L - α - 2k = ⌈α⌉ - α ≥ 0`，因此 Duhamel 公式中的 `∫_0^1 u^{L-α-2k} du` 收敛；
3. `L + 1 ≥ α`，因此 `max(L+1, α) = L+1`，竖直线指数确为 `L + 3/2 - σ`；
4. 近端积分的收敛条件 `σ + 1 - α = 1 - δ > 0` 与远端的 `α - σ = δ > 0`；
5. 指数 `κ = L + 3/2 - σ` 本身为正；
6. `n = 1` 时 `α = 1/2, k = 1, L = 3`（核验点 B11）。

任何一条不成立，路线 B 的 (B.1)/(B.5) 就会失效；本文件把它们全部机器检验。
-/

/-- 路线 B 的截断参数。 -/
noncomputable def kParam (α : ℝ) : ℕ := ⌊α⌋₊ + 1

/-- 路线 B 的参数构造截断阶。 -/
noncomputable def LParam (α : ℝ) : ℕ := 2 * kParam α + ⌈α⌉₊

/-- `k > α`：`(1+Δ)^{-k}` 的迹类性（需要 `k > n/2`）。 -/
theorem alpha_lt_kParam (α : ℝ) : α < (kParam α : ℝ) := by
  unfold kParam
  push_cast
  exact Nat.lt_floor_add_one α

/-- `L - α - 2k = ⌈α⌉ - α ≥ 0`：Duhamel 积分 `∫₀¹ u^{L-α-2k} du` 收敛。 -/
theorem LParam_sub (α : ℝ) :
    (LParam α : ℝ) - α - 2 * (kParam α : ℝ) = (⌈α⌉₊ : ℝ) - α := by
  unfold LParam kParam
  push_cast
  ring

theorem LParam_sub_nonneg (α : ℝ) :
    0 ≤ (LParam α : ℝ) - α - 2 * (kParam α : ℝ) := by
  rw [LParam_sub]
  linarith [Nat.le_ceil α]

/-- `L + 1 ≥ α`：因此 `max(L+1, α) = L+1`，(B.5) 的指数确为 `L + 3/2 - σ`。 -/
theorem alpha_le_LParam_succ (α : ℝ) : α ≤ (LParam α : ℝ) + 1 := by
  have h1 : α ≤ (⌈α⌉₊ : ℝ) := Nat.le_ceil α
  have h2 : (⌈α⌉₊ : ℝ) ≤ (LParam α : ℝ) := by
    unfold LParam
    push_cast
    linarith
  linarith

theorem max_LParam_succ (α : ℝ) : max ((LParam α : ℝ) + 1) α = (LParam α : ℝ) + 1 :=
  max_eq_left (alpha_le_LParam_succ α)

/-- 近端积分 `∫₀¹ r^{σ-α} dr` 的收敛条件 `σ + 1 - α > 0`（`σ = α - δ`）。 -/
theorem near_exponent_pos (α δ : ℝ) (hδ1 : δ < 1) : 0 < (α - δ) + 1 - α := by linarith

/-- 远端积分 `∫₁^∞ r^{σ-α-1} dr` 的收敛条件 `α - σ > 0`。 -/
theorem far_exponent_pos (α δ : ℝ) (hδ0 : 0 < δ) : 0 < α - (α - δ) := by linarith

/-- 论文 (B.5) 的指数 `κ = L + 3/2 - σ` 为正（`σ = α - δ`，`0 < δ < 1`）。 -/
theorem kappa_pos (α δ : ℝ) (hδ0 : 0 < δ) : 0 < (LParam α : ℝ) + 3 / 2 - (α - δ) := by
  have h1 : α ≤ (LParam α : ℝ) + 1 := alpha_le_LParam_succ α
  linarith

/-- 论文 (B.5) 的指数与 `max(L+1, α) - σ + 1/2` 一致：核对 Stirling 幂次的合并。 -/
theorem kappa_eq_max (α δ : ℝ) :
    (LParam α : ℝ) + 3 / 2 - (α - δ) = max ((LParam α : ℝ) + 1) α - (α - δ) + 1 / 2 := by
  rw [max_LParam_succ]
  ring

/-- 一维情形（核验点 B11）：`α = 1/2` 时 `k = 1`，`L = 3`。 -/
theorem one_dim_params : kParam (1 / 2) = 1 ∧ LParam (1 / 2) = 3 := by
  constructor
  · unfold kParam
    norm_num
  · unfold LParam kParam
    norm_num

/-- 一维时近端积分在 `Re s > -1/2` 收敛，`σ = 1/2 - δ` 落在其中。 -/
theorem one_dim_near (δ : ℝ) (hδ1 : δ < 1) : -(1 / 2 : ℝ) < 1 / 2 - δ := by linarith

/-- 与包内形式化定理的指数比较：包内 `growth` 取 `κ = 3 + M + M₂`，
其中热核路线 `M = L + 1`、`M₂ = α`（`α = n/2 ≥ 0`，`0 < δ < 1`）。
该指数不小于论文 (B.5) 的 `L + 3/2 - σ`，即机器检验的界比论文声称的略弱，
但仍给出 `κ > 0`，足以回答原题。 -/
theorem packaged_kappa_ge_paper (α δ : ℝ) (hα : 0 ≤ α) (hδ1 : δ < 1) :
    (LParam α : ℝ) + 3 / 2 - (α - δ) ≤ 3 + ((LParam α : ℝ) + 1) + α := by
  linarith

#print axioms alpha_lt_kParam
#print axioms LParam_sub_nonneg
#print axioms alpha_le_LParam_succ
#print axioms kappa_pos
#print axioms kappa_eq_max
#print axioms one_dim_params
#print axioms packaged_kappa_ge_paper

end RouteBParams
