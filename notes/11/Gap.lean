module
public import Mathlib
public import Core

@[expose] public section


/-!
# Arithmetic of two cuts around an isolated decimal position

Scaling by q · 10^f makes the earlier terms integer multiples of 10^g.
The central coefficient is positive, and the remaining terms together
have absolute value less than one half.
-/

open Finset
noncomputable section

namespace Seam

private lemma scaled_gap (m : ℤ) (g : ℕ) {u r : ℝ}
    (hu : 1 ≤ u) (hstep : 2 * u ≤ 10 ^ g) (hr : |r| ≤ 1 / 2) :
    1 / 2 ≤ |(m : ℝ) * 10 ^ g + u + r| := by
  have hu0 : 0 ≤ u := by linarith
  have hu' : u ≤ |(m : ℝ) * 10 ^ g + u| := by
    by_cases hz : m = 0
    · simp [hz, abs_of_nonneg hu0]
    have hm : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    have hm' : (10 : ℝ)^g ≤ |(m : ℝ) * 10 ^ g| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ g)]
      exact le_mul_of_one_le_left (by positivity) hm
    have ht := abs_add_le ((m : ℝ) * 10 ^ g + u) (-u)
    rw [add_neg_cancel_right, abs_neg, abs_of_nonneg hu0] at ht
    linarith
  have ht := abs_add_le ((m : ℝ) * 10 ^ g + u + r) (-r)
  rw [add_neg_cancel_right, abs_neg] at ht
  linarith

private lemma split_position (a : ℤ) (e q f g : ℕ) (hq : 0 < q) (hg : 0 < g)
    (hgap : e = f ∨ e + g ≤ f ∨ f + g ≤ e) :
    ((q : ℝ) * 10 ^ f) * ((a : ℝ) / (q * 10 ^ e)) =
      (↑(if e + g ≤ f then a * (10 : ℤ) ^ (f - (e + g)) else 0) : ℝ) * 10 ^ g +
      (if e = f then (a : ℝ) else 0) +
      (if f + g ≤ e then (a : ℝ) / 10 ^ (e - f) else 0) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  rcases hgap with he | he | he
  · rw [ite_eq_right (by omega : ¬ e + g ≤ f), ite_eq_left he, ite_eq_right (by omega : ¬ f + g ≤ e), he]
    simp only [Int.cast_zero, zero_mul, zero_add, add_zero]
    field_simp
  · rw [ite_eq_left he, ite_eq_right (by omega : e ≠ f), ite_eq_right (by omega : ¬ f + g ≤ e)]
    simp only [add_zero]
    push_cast
    rw [pow_sub₀ (10 : ℝ) (by norm_num) he, pow_add]
    field_simp
  · rw [ite_eq_right (by omega : ¬ e + g ≤ f), ite_eq_right (by omega : e ≠ f), ite_eq_left he]
    simp only [Int.cast_zero, zero_mul, add_zero, zero_add]
    rw [pow_sub₀ (10 : ℝ) (by norm_num) (by omega : f ≤ e)]
    field_simp

/-- A positive contribution at position f cannot be erased by earlier or
later contributions when the intervening empty bands cover the total cost. -/
theorem finite_gap {I : Type} [Fintype I] (a : I → ℤ) (e : I → ℕ) (q B f g : ℕ)
    (hq : 0 < q) (hg : 0 < g)
    (hb : ∀ i, (a i).natAbs ≤ B)
    (hgap : ∀ i, e i = f ∨ e i + g ≤ f ∨ f + g ≤ e i)
    (hsign : ∀ i, e i = f → 0 ≤ a i)
    (hw : ∃ i, e i = f ∧ 0 < a i)
    (hcost : 4 * Fintype.card I * B < 10^g) :
    1 / (2 * (q : ℝ) * 10^f) ≤ |∑ i, (a i : ℝ) / ((q : ℝ) * 10^e i)| := by
  let m (i : I) : ℤ := if e i + g ≤ f then a i * 10^(f - (e i + g)) else 0
  let u (i : I) : ℝ := if e i = f then (a i : ℝ) else 0
  let r (i : I) : ℝ := if f + g ≤ e i then (a i : ℝ) / 10^(e i - f) else 0
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hB (i : I) : |(a i : ℝ)| ≤ (B : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hb i
  have hc : 4 * (Fintype.card I : ℝ) * B < (10 : ℝ)^g := by exact_mod_cast hcost
  have hu : 1 ≤ ∑ i, u i := by
    obtain ⟨i, hi, ha⟩ := hw
    have hp (j : I) (_hj : j ∈ univ) : 0 ≤ u j := by
      unfold u
      split
      next h => exact Int.cast_nonneg (hsign j h)
      next => exact le_rfl
    have hi' : 1 ≤ u i := by
      simp only [u, hi, ite_true]
      exact_mod_cast (by omega : 1 ≤ a i)
    exact hi'.trans (single_le_sum hp (mem_univ i))
  have hstep : 2 * (∑ i, u i) ≤ 10^g := by
    have hp (j : I) (_hj : j ∈ univ) : u j ≤ (B : ℝ) := by
      unfold u
      split
      · exact (le_abs_self _).trans (hB j)
      · exact Nat.cast_nonneg B
    have ht := sum_le_card_nsmul univ u (B : ℝ) hp
    rw [card_univ, nsmul_eq_mul] at ht
    linarith
  have hr : |∑ i, r i| ≤ 1 / 2 := by
    have hp (i : I) (_hi : i ∈ univ) : |r i| ≤ (B : ℝ) / 10^g := by
      unfold r
      split
      next h =>
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10^(e i - f))]
        exact div_le_div₀ (by positivity) (hB i) (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      next => rw [abs_zero]; positivity
    have ht := sum_le_card_nsmul univ (fun i => |r i|) ((B : ℝ) / 10^g) hp
    rw [card_univ, nsmul_eq_mul, ← mul_div_assoc] at ht
    refine (abs_sum_le_sum_abs r univ).trans (ht.trans ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show (0 : ℝ) < 10^g by positivity]
  have hsplit : ((q : ℝ) * 10^f) * (∑ i, (a i : ℝ) / ((q : ℝ) * 10^(e i))) =
      ((↑(∑ i, m i) : ℝ) * 10^g + (∑ i, u i) + ∑ i, r i) := by
    rw [mul_sum, Int.cast_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => split_position (a i) (e i) q f g hq hg (hgap i))
  have hs := scaled_gap (∑ i, m i) g hu hstep hr
  rw [← hsplit, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < q * 10^f)] at hs
  rw [div_le_iff₀ (by positivity)]
  linarith

end Seam

#print axioms Seam.finite_gap
