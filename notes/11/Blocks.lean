module
public import Mathlib

@[expose] public section

/-! Exact finite identities for block lengths and Champernowne sums. -/

namespace Digital.Blocks

open Finset

/-- Total number of digits, with the block of width `j+1` comprising
    the integers from `a j` inclusive to `a (j+1)` exclusive. -/
def width (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ range k, (j+1) * (a (j+1) - a j)

theorem width_succ (a : ℕ → ℕ) (k : ℕ) :
    width a (k+1) = width a k + (k+1) * (a (k+1) - a k) := by
  exact sum_range_succ _ k

theorem width_add_sum (a : ℕ → ℕ) (ha : Monotone a) (k : ℕ) :
    width a k + ∑ j ∈ range k, a j = k * a k := by
  induction k with
  | zero => simp [width]
  | succ k ih =>
    have hm : (k+1) * a k ≤ (k+1) * a (k+1) :=
      Nat.mul_le_mul_left _ (ha (Nat.le_succ k))
    rw [width_succ, sum_range_succ, Nat.mul_sub]
    rw [Nat.succ_mul, Nat.succ_mul] at hm
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

theorem width_eq (a : ℕ → ℕ) (ha : Monotone a) (k : ℕ) :
    width a k = k * a k - ∑ j ∈ range k, a j := by
  have h := width_add_sum a ha k
  omega

/-- Arithmetic potential for radix B starting at N. -/
def S (B N : ℚ) : ℚ := N / (B-1) + 1 / (B-1)^2

theorem S_step (B N : ℚ) (hB : 1 < B) :
    S B N * B = N + S B (N+1) := by
  have h : B - 1 ≠ 0 := by linarith
  unfold S
  field_simp
  ring

theorem S_block (B N : ℚ) (hB : 1 < B) (m : ℕ) :
    (∑ j ∈ range m, (N+j) / B^(j+1)) =
        S B N - S B (N+m) / B^m := by
  have h : B ≠ 0 := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ, Nat.cast_succ, ← add_assoc N (m : ℚ) 1]
    have hs := S_step B (N+m) hB
    field_simp
    linear_combination -hs


/-- A single finite block, for any rational-valued sequence with a potential. -/
theorem block (f A : ℕ → ℚ) (B : ℚ) (hB : B ≠ 0)
    (hA : ∀ n, A n * B = f n + A (n+1)) (N m : ℕ) :
    (∑ j ∈ range m, f (N+j) / B^(j+1)) =
        A N - A (N+m) / B^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ, ← Nat.add_assoc N m 1]
    have hs := hA (N+m)
    field_simp
    linear_combination -hs

def blockPrefix (f : ℕ → ℚ) (a : ℕ → ℕ) (b : ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ range k,
    (∑ i ∈ range (a (j+1) - a j), f (a j+i) / (b^(j+1))^(i+1)) / b^(width a j)

theorem prefix_eq (f : ℕ → ℚ) (a : ℕ → ℕ) (b : ℚ) (k : ℕ)
    (ha : Monotone a) (hb : b ≠ 0) (A : ℕ → ℕ → ℚ)
    (hA : ∀ j n, A j n * b^(j+1) = f n + A j (n+1)) :
    blockPrefix f a b k = A 0 (a 0) +
      (∑ j ∈ range k, (A (j+1) (a (j+1)) - A j (a (j+1))) / b^(width a (j+1)))
        - A k (a k) / b^(width a k) := by
  induction k with
  | zero => simp [blockPrefix, width]
  | succ k ih =>
    unfold blockPrefix at *
    rw [sum_range_succ, ih, sum_range_succ]
    rw [block f (A k) (b^(k+1)) (pow_ne_zero _ hb) (hA k),
        Nat.add_sub_of_le (ha (Nat.le_succ k)), width_succ, pow_add b (width a k), pow_mul]
    ring

theorem champernowne_prefix (a : ℕ → ℕ) (b : ℚ) (k : ℕ)
    (ha : Monotone a) (hb : 1 < b) :
    blockPrefix (fun n => n) a b k = S b (a 0) +
      (∑ j ∈ range k, (S (b^(j+2)) (a (j+1)) - S (b^(j+1)) (a (j+1))) /
        b^(width a (j+1))) - S (b^(k+1)) (a k) / b^(width a k) := by
  have hA : ∀ j n : ℕ, S (b^(j+1)) n * b^(j+1) =
      n + S (b^(j+1)) ((n+1 : ℕ) : ℚ) := by
    intro j n
    rw [Nat.cast_succ]
    exact S_step _ _ (one_lt_pow₀ hb (Nat.succ_ne_zero j))
  have hz : b ≠ 0 := by linarith
  simpa only [zero_add, pow_one] using
    prefix_eq (fun n => n) a b k ha hz (fun j n => S (b^(j+1)) n) hA

/-- Binomial induction gives a positive potential, strictly decreasing in the radix. -/
theorem power_potential (m : ℕ) :
    ∃ A : ℚ → ℕ → ℚ,
      (∀ B : ℚ, 1 < B → ∀ n, A B n * B = (n : ℚ)^m + A B (n+1)) ∧
      (∀ B : ℚ, 1 < B → ∀ n : ℕ, 0 < n → 0 < A B n) ∧
      (∀ B D : ℚ, 1 < B → B < D → ∀ n : ℕ, 0 < n → A D n < A B n) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    choose! A hA using ih
    let T := fun (B : ℚ) (n : ℕ) => ∑ j ∈ range m, A j B n * (m.choose j : ℚ)
    have hT : ∀ B : ℚ, 1 < B → ∀ n : ℕ, 0 < n → 0 < (n : ℚ)^m + T B n := by
      intro B hB n hn
      refine add_pos_of_pos_of_nonneg (by positivity) (sum_nonneg ?_)
      intro j hj
      exact mul_nonneg ((hA j (mem_range.mp hj)).2.1 B hB n hn).le (by positivity)
    refine ⟨fun B n => ((n : ℚ)^m + T B n) / (B-1), ?_, ?_, ?_⟩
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
          ((hA j (mem_range.mp hj)).2.2 B D hB hBD n hn).le (by positivity)
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right (add_le_add_right hlt _) (by linarith))
        (div_lt_div_of_pos_left (hT B hB n hn) (sub_pos.mpr hB) (by linarith))

/-- First index whose m-th power reaches b^k. -/
def threshold (b m : ℕ) (hm : 0 < m) (k : ℕ) : ℕ :=
  Nat.find (show ∃ n : ℕ, b^k ≤ n^m from ⟨b^k, Nat.le_pow hm⟩)

theorem threshold_le_iff (b m : ℕ) (hm : 0 < m) (k n : ℕ) :
    threshold b m hm k ≤ n ↔ b^k ≤ n^m := by
  constructor
  · intro h
    exact (Nat.find_spec (show ∃ n : ℕ, b^k ≤ n^m from ⟨b^k, Nat.le_pow hm⟩)).trans
      (Nat.pow_le_pow_left h _)
  · exact Nat.find_min' (show ∃ n : ℕ, b^k ≤ n^m from ⟨b^k, Nat.le_pow hm⟩)

theorem threshold_mono (b m : ℕ) (hb : 1 < b) (hm : 0 < m) :
    Monotone (threshold b m hm) := by
  intro k l hkl
  rw [threshold_le_iff]
  exact (Nat.pow_le_pow_right (by omega : 0 < b) hkl).trans
    ((threshold_le_iff b m hm l _).mp le_rfl)

theorem threshold_pos (b m : ℕ) (hb : 1 < b) (hm : 0 < m) (k : ℕ) :
    0 < threshold b m hm k := by
  rw [← not_le, threshold_le_iff, zero_pow hm.ne']
  exact not_le_of_gt (pow_pos (by omega) k)

/-- Finite prefix formula with strictly negative correction at every boundary. -/
theorem powers_prefix (b m : ℕ) (hb : 1 < b) (hm : 0 < m) :
    let a := threshold b m hm
    ∃ A : ℕ → ℕ → ℚ,
      (∀ j n, A j n * (b : ℚ)^(j+1) = (n : ℚ)^m + A j (n+1)) ∧
      (∀ j, A (j+1) (a (j+1)) - A j (a (j+1)) < 0) ∧
      ∀ k, blockPrefix (fun n => (n : ℚ)^m) a b k = A 0 (a 0) +
        (∑ j ∈ range k, (A (j+1) (a (j+1)) - A j (a (j+1))) / (b : ℚ)^(width a (j+1)))
          - A k (a k) / (b : ℚ)^(width a k) := by
  intro a
  obtain ⟨S', hs, _, hd⟩ := power_potential m
  have h : 1 < (b : ℚ) := by exact_mod_cast hb
  let A := fun j => S' ((b : ℚ)^(j+1))
  have hA : ∀ j n, A j n * (b : ℚ)^(j+1) = (n : ℚ)^m + A j (n+1) :=
    fun j => hs _ (one_lt_pow₀ h (Nat.succ_ne_zero j))
  refine ⟨A, hA, ?_, fun k => prefix_eq _ a b k (threshold_mono b m hb hm) (by linarith) A hA⟩
  intro j
  exact sub_neg.mpr (hd _ _ (one_lt_pow₀ h (Nat.succ_ne_zero j))
    (pow_right_strictMono₀ h (Nat.lt_succ_self (j+1))) _ (threshold_pos b m hb hm _))

end Digital.Blocks


#print axioms Digital.Blocks.width_eq
#print axioms Digital.Blocks.S_block
#print axioms Digital.Blocks.prefix_eq
#print axioms Digital.Blocks.champernowne_prefix


#print axioms Digital.Blocks.powers_prefix
#print axioms Digital.Blocks.threshold_le_iff
#print axioms Digital.Blocks.power_potential

