module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Tauto
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace Dorfer

def PXor (p q : Prop) : Prop := (p ∧ ¬ q) ∨ (¬ p ∧ q)

def Between (a b x : ℕ) : Prop := (a < x ∧ x < b) ∨ (b < x ∧ x < a)

def Distinct4 (a b c d : ℕ) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- Alternation of four distinct vertices in the cyclic order cut at 0. -/
def Cross (a b c d : ℕ) : Prop :=
  Distinct4 a b c d ∧ PXor (Between a b c) (Between a b d)

def Parity (a b c d : ℕ) : Prop :=
  PXor (PXor (a < c) (a < d)) (PXor (b < c) (b < d))

private theorem between_xor {a b x : ℕ} (ha : x ≠ a) (hb : x ≠ b) :
    Between a b x ↔ PXor (a < x) (b < x) := by
  unfold Between PXor
  omega

/-- Crossings can be tested by four cross-comparisons; moving across the
    linear cut toggles two comparisons and therefore preserves parity. -/
theorem cross_iff_parity {a b c d : ℕ} (h : Distinct4 a b c d) :
    Cross a b c d ↔ Parity a b c d := by
  rcases h with ⟨hab, hac, had, hbc, hbd, hcd⟩
  unfold Cross Parity
  rw [between_xor hac.symm hbc.symm, between_xor had.symm hbd.symm]
  have hD : Distinct4 a b c d := ⟨hab, hac, had, hbc, hbd, hcd⟩
  simp only [hD, true_and]
  unfold PXor
  tauto

def gap (k : ℕ) : ℕ := 2 * k + 1

/-- Retained vertices have coordinates 2i; the right endpoint of the
    final retained gap wraps to zero. -/
def endpoint (n k : ℕ) (right : Bool) : ℕ :=
  if right then (if k + 1 = n then 0 else 2 * k + 2) else 2 * k

def wraps (n k : ℕ) (right : Bool) : Prop := right = true ∧ k + 1 = n

private theorem endpoint_lt_tip {n k b : ℕ} {u : Bool}
    (hb : b < n) (hne : endpoint n k u ≠ 2 * b) :
    (endpoint n k u < 2 * b) ↔ PXor (wraps n k u) (gap k < 2 * b) := by
  cases u <;> by_cases hw : k + 1 = n <;>
    simp [endpoint, wraps, gap, PXor, *] at * <;> omega

private theorem tip_lt_endpoint {n k a : ℕ} {u : Bool}
    (ha : a < n) (hne : 2 * a ≠ endpoint n k u) :
    (2 * a < endpoint n k u) ↔ PXor (wraps n k u) (2 * a < gap k) := by
  cases u <;> by_cases hw : k + 1 = n <;>
    simp [endpoint, wraps, gap, PXor, *] at * <;> omega

private theorem endpoint_lt_endpoint {n i j : ℕ} {u v : Bool}
    (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (hne : endpoint n i u ≠ endpoint n j v) :
    (endpoint n i u < endpoint n j v) ↔
      PXor (PXor (wraps n i u) (wraps n j v)) (gap i < gap j) := by
  cases u <;> cases v <;>
    by_cases hiw : i + 1 = n <;> by_cases hjw : j + 1 = n <;>
    simp [endpoint, wraps, gap, PXor, *] at * <;> omega

private theorem cancel_wraps (p q r s u v : Prop) :
    PXor (PXor (PXor (PXor u v) p) (PXor u q)) (PXor (PXor v r) s) ↔
    PXor (PXor p q) (PXor r s) := by
  classical
  by_cases hu : u <;> by_cases hv : v <;>
    simp [PXor, hu, hv] <;> tauto

/-- An actual crossing of boundary-gate locks survives sliding each
    chosen endpoint into its virtual gap, even across the cyclic cut. -/
theorem slide_crossing_to_gaps {n i j a b : ℕ} {u v : Bool}
    (hi : i < n) (hj : j < n) (ha : a < n) (hb : b < n) (hij : i ≠ j)
    (h : Cross (endpoint n i u) (2 * a) (endpoint n j v) (2 * b)) :
    Cross (gap i) (2 * a) (gap j) (2 * b) := by
  have hD := h.1
  obtain ⟨_, hiJ, hiB, haJ, haB, _⟩ := hD
  have hg : Distinct4 (gap i) (2 * a) (gap j) (2 * b) := by
    unfold Distinct4 gap
    exact ⟨by omega, by omega, by omega, by omega, haB, by omega⟩
  apply (cross_iff_parity hg).mpr
  have hp := (cross_iff_parity h.1).mp h
  unfold Parity at hp ⊢
  rw [endpoint_lt_endpoint hi hj hij hiJ, endpoint_lt_tip hb hiB,
    tip_lt_endpoint ha haJ] at hp
  exact (cancel_wraps _ _ _ _ _ _).mp hp

/-- For the three increasing event types, old/old and new/new
    compatibility imply earlier-new/later-old compatibility. -/
theorem increasing_gates {r₁ r₂ a₁ a₂ b₁ b₂ : ℕ}
    (hr : r₁ < r₂)
    (ht : (r₁ < a₁ ∧ a₁ < b₁ ∧ r₂ < a₂ ∧ a₂ < b₂) ∨
      (a₁ < b₁ ∧ b₁ < r₁ ∧ a₂ < b₂ ∧ b₂ < r₂) ∨
      (b₁ < r₁ ∧ r₁ < a₁ ∧ b₂ < r₂ ∧ r₂ < a₂))
    (ho : ¬ Cross r₁ a₁ r₂ a₂) (hn : ¬ Cross r₁ b₁ r₂ b₂) :
    ¬ Cross r₁ b₁ r₂ a₂ := by
  unfold Cross Distinct4 PXor Between at *
  rcases ht with h | h | h <;> omega

/-- The other three types are scheduled in decreasing gap order. -/
theorem decreasing_gates {r₁ r₂ a₁ a₂ b₁ b₂ : ℕ}
    (hr : r₂ < r₁)
    (ht : (r₁ < b₁ ∧ b₁ < a₁ ∧ r₂ < b₂ ∧ b₂ < a₂) ∨
      (b₁ < a₁ ∧ a₁ < r₁ ∧ b₂ < a₂ ∧ a₂ < r₂) ∨
      (a₁ < r₁ ∧ r₁ < b₁ ∧ a₂ < r₂ ∧ r₂ < b₂))
    (ho : ¬ Cross r₁ a₁ r₂ a₂) (hn : ¬ Cross r₁ b₁ r₂ b₂) :
    ¬ Cross r₁ b₁ r₂ a₂ := by
  unfold Cross Distinct4 PXor Between at *
  rcases ht with h | h | h <;> omega

end Dorfer
