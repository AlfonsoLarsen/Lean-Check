module

public import Kepler.Core

/-! Separación de los restos bajo la hipótesis de racionalidad. -/

@[expose] public section

open Finset

namespace Kepler

/-- The integral part of the shifted row, as a finite geometric progression. -/
def wholeRow (b a N : ℕ) : ℕ :=
  b ^ (N % a) * ∑ i ∈ range (N / a), (b ^ a) ^ i

theorem wholeRow_cast {b a N : ℕ} (hb : 2 ≤ b) (ha : 0 < a) :
    ((b : ℝ) ^ N - 1) * row b a - remRow b a N = (wholeRow b a N : ℝ) := by
  have hd : (b : ℝ) ^ a - 1 ≠ 0 := ((Nat.cast_pos.mpr ha).trans_le (pow_sub_one_ge hb)).ne'
  unfold row remRow wholeRow
  rw [← mul_div_assoc, mul_one, ← sub_div, div_eq_iff hd]
  push_cast
  rw [mul_assoc, geom_sum_mul, ← pow_mul, mul_sub, ← pow_add, Nat.mod_add_div]
  ring

/-- Only rows with index at most N can contribute a nonzero integral part. -/
theorem shifted_sum {b : ℕ} {A : Set ℕ} (hb : 2 ≤ b)
    (ha : ∀ a ∈ A, 0 < a) (hs : Summable (fun a : A => row b a.val)) (N : ℕ) :
    ∃ J : ℕ, ((b : ℝ) ^ N - 1) * (∑' a : A, row b a.val) -
      (∑' a : A, remRow b a.val N) = (J : ℝ) := by
  classical
  let s : Finset A := (range (N + 1)).preimage Subtype.val Subtype.val_injective.injOn
  refine ⟨∑ a ∈ s, wholeRow b a.val N, ?_⟩
  calc
    _ = ∑' a : A, (((b : ℝ) ^ N - 1) * row b a.val - remRow b a.val N) := by
      rw [Summable.tsum_sub (hs.mul_left _) (remRow_summable hb ha hs N), tsum_mul_left]
    _ = ∑' a : A, (wholeRow b a.val N : ℝ) :=
      tsum_congr (fun a => wholeRow_cast hb (ha a.val a.property))
    _ = ∑ a ∈ s, (wholeRow b a.val N : ℝ) := by
      apply tsum_eq_sum
      intro a h
      have hgt : N < a.val := by
        simp only [s, Finset.mem_preimage, Finset.mem_range] at h
        omega
      simp [wholeRow, Nat.div_eq_of_lt hgt]
    _ = _ := (Nat.cast_sum s (fun a => wholeRow b a.val N)).symm

/-- A rational Lambert sum forces a uniform gap for every positive shifted remainder. -/
theorem separation {b : ℕ} {A : Set ℕ} (hb : 2 ≤ b) (ha : ∀ a ∈ A, 0 < a)
    (hi : A.Infinite) (hs : Summable (fun a : A => row b a.val))
    (hr : ¬ Irrational (∑' a : A, row b a.val)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, 0 < N → ε ≤ ∑' a : A, remRow b a.val N := by
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hr
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.pos
  have hnum : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ hd.ne']
  refine ⟨1 / (q.den : ℝ), div_pos one_pos hd, ?_⟩
  intro N hN
  obtain ⟨a, haA, hNa⟩ := hi.exists_gt N
  have hpos : 0 < ∑' u : A, remRow b u.val N := by
    refine (remRow_summable hb ha hs N).tsum_pos
      (fun u => remRow_nonneg hb (ha u.val u.property)) ⟨a, haA⟩ ?_
    change 0 < remRow b a N
    rw [remRow, Nat.mod_eq_of_lt hNa]
    exact div_pos ((Nat.cast_pos.mpr hN).trans_le (pow_sub_one_ge hb))
      ((Nat.cast_pos.mpr (ha a haA)).trans_le (pow_sub_one_ge hb))
  obtain ⟨J, hJ⟩ := shifted_sum hb ha hs N
  rw [hq] at hJ
  have hrem : (∑' a : A, remRow b a.val N) = ((b : ℝ) ^ N - 1) * (q : ℝ) - J := by
    linarith only [hJ]
  let z : ℤ := ((b : ℤ) ^ N - 1) * q.num - (J : ℤ) * q.den
  have hz : (∑' a : A, remRow b a.val N) * (q.den : ℝ) = (z : ℝ) := by
    rw [hrem, sub_mul, mul_assoc, hnum]
    simp [z]
  have hzpos : 0 < (z : ℝ) := hz ▸ mul_pos hpos hd
  have hzint : 0 < z := by exact_mod_cast hzpos
  rw [div_le_iff₀ hd, hz]
  exact_mod_cast (show (1 : ℤ) ≤ z by omega)

end Kepler
