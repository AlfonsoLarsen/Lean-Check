module

public import Kepler.Period

/-! Cota uniforme de las filas que quedan fuera del bloque finito. -/

@[expose] public section

open Finset

namespace Kepler

/-- A pointwise bound when the exponent is less than half of the modulus. -/
theorem remRow_of_twice_lt {b a N : ℕ} (hb : 2 ≤ b) (h : 2 * N < a) :
    remRow b a N ≤ 2 / (a : ℝ) := by
  have ha : 0 < a := by omega
  have hN : N < a := by omega
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hd : 0 < (b : ℝ) ^ a - 1 := haR.trans_le (pow_sub_one_ge hb)
  have hx : 0 ≤ (b : ℝ) ^ N - 1 := (Nat.cast_nonneg N).trans (pow_sub_one_ge hb)
  have hy : 0 ≤ (b : ℝ) ^ (a - N) - 1 :=
    (Nat.cast_nonneg (a - N)).trans (pow_sub_one_ge hb)
  have hgap : (a : ℝ) ≤ 2 * ((a - N : ℕ) : ℝ) := by
    exact_mod_cast (show a ≤ 2 * (a - N) by omega)
  have hbound : (a : ℝ) ≤ 2 * (b : ℝ) ^ (a - N) := by
    linarith only [hgap, pow_sub_one_ge (b := b) (a := a - N) hb]
  unfold remRow
  rw [Nat.mod_eq_of_lt hN, div_le_div_iff₀ hd haR]
  calc
    _ ≤ ((b : ℝ) ^ N - 1) * (2 * (b : ℝ) ^ (a - N)) :=
      mul_le_mul_of_nonneg_left hbound hx
    _ ≤ 2 * ((b : ℝ) ^ a - 1) := by
      have hm : (b : ℝ) ^ N * (b : ℝ) ^ (a - N) = (b : ℝ) ^ a := by
        rw [← pow_add, Nat.add_sub_of_le hN.le]
      linarith only [hm, hy]

/-- A bound uniform in the sample length, including incomplete periods. -/
theorem sum_rem_uniform {b a Q T : ℕ} (hb : 2 ≤ b) (ha : 0 < a) (hQ : 0 < Q) :
    (∑ t ∈ range T, remRow b a (Q * (t + 1))) ≤
      (3 * (Q : ℝ)) * (T : ℝ) / (a : ℝ) := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  by_cases ht : a ≤ 2 * Q * T
  · let U := a * (T / a + 1)
    have hu : T ≤ U := (Nat.lt_mul_div_succ T ha).le
    have hUT : U ≤ 3 * Q * T := by
      have hdiv : a * (T / a) ≤ T := Nat.mul_div_le T a
      have hQT : T ≤ Q * T := by
        simpa using Nat.mul_le_mul_right T (show 1 ≤ Q from hQ)
      dsimp [U]
      rw [Nat.mul_add, Nat.mul_one]
      rw [Nat.mul_assoc] at ht ⊢
      omega
    calc
      _ ≤ ∑ t ∈ range U, remRow b a (Q * (t + 1)) :=
        sum_le_sum_of_subset_of_nonneg (range_mono hu) fun _ _ _ => remRow_nonneg hb ha
      _ ≤ (U : ℝ) / (a : ℝ) := sum_rem_period hb ha (dvd_mul_right a _)
      _ ≤ _ := (div_le_div_iff_of_pos_right haR).2 (by exact_mod_cast hUT)
  · have hlarge : 2 * (Q * T) < a := by
      rw [← Nat.mul_assoc]
      exact lt_of_not_ge ht
    calc
      _ ≤ ∑ _t ∈ range T, (2 : ℝ) / (a : ℝ) := by
        apply sum_le_sum
        intro t h
        have hnext : t + 1 ≤ T := mem_range.mp h
        exact remRow_of_twice_lt hb
          ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left Q hnext)).trans_lt hlarge)
      _ = (2 : ℝ) * (T : ℝ) / (a : ℝ) := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_div_assoc, mul_comm (T : ℝ)]
      _ ≤ _ := by
        have hQT : 2 * T ≤ 3 * Q * T := Nat.mul_le_mul_right T (by omega)
        exact (div_le_div_iff_of_pos_right haR).2 (by exact_mod_cast hQT)

end Kepler
