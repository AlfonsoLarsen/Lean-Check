module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity

/-! Binet's formula on the reciprocal side and a geometric bound on every subsequence. -/

@[expose] public section

namespace Kepler.Fib

/-- The contracting real parameter for Binet's formula. -/
noncomputable def t : ℝ := Real.goldenRatio⁻¹

theorem t_pos : 0 < t := inv_pos.mpr Real.goldenRatio_pos

theorem t_lt_one : t < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

/-- The denominator in the reciprocal expansion stays uniformly away from zero. -/
theorem denom_ge (n : ℕ) (hn : 0 < n) :
    1 - t ≤ 1 - (-1 : ℝ)^n * t^(2*n) := by
  have hs : (-1 : ℝ)^n ≤ 1 := (le_abs_self _).trans_eq (abs_neg_one_pow _)
  apply sub_le_sub_left
  exact (mul_le_of_le_one_left (pow_nonneg t_pos.le _) hs).trans
    (pow_le_of_le_one t_pos.le t_lt_one.le (Nat.mul_pos (by decide) hn).ne')

/-- Binet's formula for reciprocal Fibonacci numbers, with the alternating sign retained. -/
theorem binet_recip (n : ℕ) (hn : 0 < n) :
    1 / (Nat.fib n : ℝ) / Real.sqrt 5 = t^n / (1 - (-1 : ℝ)^n * t^(2*n)) := by
  have hs : 0 < Real.sqrt 5 := by positivity
  have hf : 0 < (Nat.fib n : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr hn)
  have hd := lt_of_lt_of_le (sub_pos.mpr t_lt_one) (denom_ge n hn)
  have hc : Real.goldenConj = -1 * t := by
    rw [neg_one_mul, t, Real.inv_goldenRatio, neg_neg]
  have hi : t^n * Real.goldenRatio^n = 1 := by
    rw [← mul_pow, t, inv_mul_cancel₀ Real.goldenRatio_ne_zero, one_pow]
  rw [← div_mul_eq_div_div, div_eq_div_iff (mul_pos hf hs).ne' hd.ne', one_mul,
    Real.coe_fib_eq, div_mul_cancel₀ _ hs.ne', mul_sub, hi, hc, mul_pow, two_mul, pow_add]
  ring

/-- The convention of division by zero in ℝ gives the term at index zero the value zero. -/
theorem series_summable {u : ℕ → ℕ} (hu : StrictMono u) :
    Summable (fun k => 1 / (Nat.fib (u k) : ℝ)) := by
  have ht := summable_geometric_of_lt_one t_pos.le t_lt_one
  have major := ((ht.comp_injective hu.injective).div_const (1 - t)).mul_right (Real.sqrt 5)
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ major
  intro k
  change 1 / (Nat.fib (u k) : ℝ) ≤ (t^(u k) / (1 - t)) * Real.sqrt 5
  rw [← div_le_iff₀ (show 0 < Real.sqrt 5 by positivity)]
  rcases Nat.eq_zero_or_pos (u k) with h | h
  · rw [h]
    simp only [Nat.fib_zero, Nat.cast_zero, div_zero, zero_div]
    exact div_nonneg (pow_nonneg t_pos.le _) (sub_pos.mpr t_lt_one).le
  · rw [binet_recip _ h]
    exact div_le_div_of_nonneg_left (pow_nonneg t_pos.le _) (sub_pos.mpr t_lt_one)
      (denom_ge _ h)

end Kepler.Fib
