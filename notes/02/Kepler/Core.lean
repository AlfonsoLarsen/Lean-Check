module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-! Basic quantities from the common-shift argument of §2.2. -/

@[expose] public section

noncomputable section
namespace Kepler

/-- One Lambert row. The final theorem uses only positive exponents. -/
def row (b a : ℕ) : ℝ := 1 / ((b : ℝ)^a - 1)

/-- Fractional contribution left by multiplying a row by b^N - 1. -/
def remRow (b a N : ℕ) : ℝ := ((b : ℝ)^(N % a) - 1) / ((b : ℝ)^a - 1)

theorem pow_sub_one_ge {b a : ℕ} (hb : 2 ≤ b) : (a : ℝ) ≤ (b : ℝ)^a - 1 := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_nonneg (show 0 ≤ (b : ℝ) ^ a by positivity) (sub_nonneg.mpr hb')]

theorem remRow_nonneg {b a N : ℕ} (hb : 2 ≤ b) (ha : 0 < a) : 0 ≤ remRow b a N := by
  have hd := (Nat.cast_pos (α := ℝ)).mpr ha
  exact div_nonneg (le_trans (Nat.cast_nonneg _) (pow_sub_one_ge hb))
    (le_trans hd.le (pow_sub_one_ge hb))

theorem row_summable {b : ℕ} {A : Set ℕ} (hb : 2 ≤ b) (ha : ∀ a ∈ A, 0 < a)
    (hm : Summable (fun a : A => 1 / (a.val : ℝ))) :
    Summable (fun a : A => row b a.val) := by
  apply Summable.of_nonneg_of_le _ _ hm
  · intro a
    exact div_nonneg zero_le_one ((Nat.cast_nonneg _).trans (pow_sub_one_ge hb))
  · intro a
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (ha a.val a.property)) (pow_sub_one_ge hb)

theorem remRow_summable {b : ℕ} {A : Set ℕ} (hb : 2 ≤ b) (ha : ∀ a ∈ A, 0 < a)
    (hs : Summable (fun a : A => row b a.val)) (N : ℕ) :
    Summable (fun a : A => remRow b a.val N) := by
  apply Summable.of_nonneg_of_le (fun a => remRow_nonneg hb (ha a.val a.property)) _
    (hs.mul_left ((b : ℝ)^N - 1))
  intro a
  simp only [remRow, row, ← mul_div_assoc, mul_one]
  apply div_le_div_of_nonneg_right _ ((Nat.cast_nonneg _).trans (pow_sub_one_ge hb))
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  exact sub_le_sub (pow_le_pow_right₀ hb' (Nat.mod_le N a.val)) le_rfl

end Kepler
