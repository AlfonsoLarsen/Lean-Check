module
public import Blocks

@[expose] public section

/-! # Rational block potentials for arbitrary powers

Binomial induction simultaneously produces the recurrence, order in the
radix, an integral numerator and a uniform polynomial majorant.
-/

namespace PowerSeam

open Finset

/-- A fixed-width continuation with denominator dividing `(B - 1)^(m+1)`
at integral radices. Its majorant depends only on the exponent. -/
theorem power_potential (m : ℕ) :
    ∃ A : ℚ → ℕ → ℚ,
      (∀ B : ℚ, 1 < B → ∀ n, A B n * B = (n : ℚ)^m + A B (n+1)) ∧
      (∀ B : ℚ, 1 < B → ∀ n : ℕ, 0 < n → 0 < A B n) ∧
      (∀ B D : ℚ, 1 < B → B < D → ∀ n : ℕ, 0 < n → A D n < A B n) ∧
      (∀ B n : ℕ, 1 < B → ∃ z : ℤ,
        A B n * ((B : ℚ) - 1)^(m+1) = (z : ℚ)) ∧
      (∃ C : ℚ, 0 < C ∧ ∀ B n : ℕ, 1 < B → 0 < n →
        A B n ≤ C * (n : ℚ)^m / ((B : ℚ) - 1)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    choose! A hA using ih
    let T := fun (B : ℚ) (n : ℕ) => ∑ j ∈ range m, A j B n * (m.choose j : ℚ)
    have hT : ∀ B : ℚ, 1 < B → ∀ n : ℕ, 0 < n → 0 < (n : ℚ)^m + T B n := by
      intro B hB n hn
      refine add_pos_of_pos_of_nonneg (by positivity) (sum_nonneg ?_)
      intro j hj
      exact mul_nonneg ((hA j (mem_range.mp hj)).2.1 B hB n hn).le (by positivity)
    refine ⟨fun B n => ((n : ℚ)^m + T B n) / (B-1), ?_, ?_, ?_, ?_, ?_⟩
    · intro B hB n
      have ht : T B n * B - T B (n+1) = ((n+1 : ℕ) : ℚ)^m - (n : ℚ)^m := by
        simp only [T, sum_mul, ← sum_sub_distrib]
        rw [Nat.cast_succ, add_pow, sum_range_succ]
        simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
        refine sum_congr rfl ?_
        intro j hj
        have hs := (hA j (mem_range.mp hj)).1 B hB n
        linear_combination (m.choose j : ℚ) * hs
      have hn : B - 1 ≠ 0 := by linarith
      field_simp
      linear_combination ht
    · intro B hB n hn
      exact div_pos (hT B hB n hn) (sub_pos.mpr hB)
    · intro B D hB hBD n hn
      have hlt : T D n ≤ T B n := by
        refine sum_le_sum ?_
        intro j hj
        exact mul_le_mul_of_nonneg_right
          ((hA j (mem_range.mp hj)).2.2.1 B D hB hBD n hn).le (by positivity)
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right (add_le_add_right hlt _) (by linarith))
        (div_lt_div_of_pos_left (hT B hB n hn) (sub_pos.mpr hB) (by linarith))
    · intro B n hB
      have h₁ : 1 < (B : ℚ) := by exact_mod_cast hB
      have hne : (B : ℚ) - 1 ≠ 0 := (sub_pos.mpr h₁).ne'
      have hz : ∀ j : ℕ, j < m → ∃ z : ℤ,
          A j B n * ((B : ℚ) - 1)^(j+1) = (z : ℚ) :=
        fun j hj => (hA j hj).2.2.2.1 B n hB
      choose! Z hZ using hz
      refine ⟨(n : ℤ)^m * ((B : ℤ) - 1)^m +
        ∑ j ∈ range m, Z j * ((B : ℤ) - 1)^(m-(j+1)) * (m.choose j : ℤ), ?_⟩
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_pow,
        Int.cast_natCast, Int.cast_sum]
      rw [pow_succ ((B : ℚ) - 1) m, mul_comm (((B : ℚ) - 1)^m) ((B : ℚ) - 1),
        ← mul_assoc, div_mul_cancel₀ _ hne, add_mul]
      refine congrArg (fun x : ℚ => (n : ℚ)^m * ((B : ℚ) - 1)^m + x) ?_
      unfold T
      rw [sum_mul]
      refine sum_congr rfl ?_
      intro j hj
      have hjm : j + 1 ≤ m := mem_range.mp hj
      rw [← hZ j (mem_range.mp hj),
        mul_assoc (A j B n) (((B : ℚ) - 1)^(j+1)) (((B : ℚ) - 1)^(m-(j+1))),
        ← pow_add, Nat.add_sub_of_le hjm]
      ring
    · have hc : ∀ j : ℕ, j < m → ∃ c : ℚ, 0 < c ∧ ∀ B n : ℕ,
          1 < B → 0 < n → A j B n ≤ c * (n : ℚ)^j / ((B : ℚ) - 1) :=
        fun j hj => (hA j hj).2.2.2.2
      choose! C hC using hc
      refine ⟨1 + ∑ j ∈ range m, C j * (m.choose j : ℚ), ?_, ?_⟩
      · refine add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg ?_)
        intro j hj
        exact mul_nonneg (hC j (mem_range.mp hj)).1.le (by positivity)
      intro B n hB hn
      have h₂ : (2 : ℚ) ≤ B := by exact_mod_cast (show 2 ≤ B by omega)
      have h₁ : (1 : ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      rw [add_mul, one_mul, sum_mul]
      refine add_le_add le_rfl ?_
      unfold T
      refine sum_le_sum ?_
      intro j hj
      have hjm : j < m := mem_range.mp hj
      have hpos := (hC j hjm).1
      have hu : A j B n ≤ C j * (n : ℚ)^m := by
        refine ((hC j hjm).2 B n hB hn).trans ?_
        rw [div_le_iff₀ (by linarith : 0 < (B : ℚ) - 1)]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ hjm.le) hpos.le).trans
          (le_mul_of_one_le_right (by positivity) (by linarith))
      exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (m.choose j : ℚ))).trans
        (le_of_eq (by ring))

end PowerSeam

#print axioms PowerSeam.power_potential
