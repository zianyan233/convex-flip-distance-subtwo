module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Dorfer

/-- For one irreducible cell, the algorithm takes the shortest
    of the two explicit constructions and its ordinary fan fallback.
    No parameter in this statement needs to be supplied to that choice. -/
theorem three_routes {m q C A B F : ℚ}
    (hm : 0 ≤ m) (hq : 1 ≤ q) (hC : C ≤ m)
    (ha : A ≤ m + C + 20000 * q)
    (hb : B ≤ (11 / 6 : ℚ) * C + 1100000 * (m - C + 3))
    (hf : F ≤ 2 * m) :
    min A (min B F) ≤ (2 - 1 / 200000000000 : ℚ) * (m + q) := by
  let z := min A (min B F)
  have hza : z ≤ A := min_le_left _ _
  have hzb : z ≤ B := (min_le_right A (min B F)).trans (min_le_left B F)
  have hzf : z ≤ F := (min_le_right A (min B F)).trans (min_le_right B F)
  have hB : B ≤ (11 / 6 : ℚ) * m + 1100000 * (m - C) + 3300000 * q := by
    linarith only [hb, hC, hq]
  have hmix : z ≤ (2 - 1 / (6 * 1100001) : ℚ) * m + 20003 * q := by
    linarith only [hza, hzb, ha, hB, hq]
  have hsmall : z ≤ (2 - 1 / (120018 * 1100001) : ℚ) * m + q := by
    linarith only [hmix, hzf, hf]
  have hdelta : (1 / 200000000000 : ℚ) ≤ 1 / (120018 * 1100001) := by
    norm_num
  have hmul := mul_le_mul_of_nonneg_right hdelta hm
  change z ≤ _
  linarith only [hsmall, hmul, hq]

/-- Exact preprocessing steps and independent component grouping preserve
    any already established approximation ratio r≥1. -/
theorem exact_step_preserves {r opt cost : ℚ} (hr : 1 ≤ r) (h : cost ≤ r * opt) :
    cost + 1 ≤ r * (opt + 1) := by
  rw [mul_add, mul_one]
  linarith only [h, hr]

end Dorfer
