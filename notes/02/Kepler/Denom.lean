module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.CharZero.Defs

/-! Denominador y numerador explícitos del prefijo de Fibonacci. -/

@[expose] public section

open Finset

namespace Kepler.Fib

/-- A common denominator for the first k reciprocal Fibonacci numbers on the list u. -/
def prefixDen (u : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∏ i ∈ range k, Nat.fib (u i)

/-- The numerator is computed in the natural numbers, independently of the target field. -/
def prefixNum (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => prefixNum u k * Nat.fib (u k) + prefixDen u k

theorem prefixDen_succ (u : ℕ → ℕ) (k : ℕ) :
    prefixDen u (k + 1) = prefixDen u k * Nat.fib (u k) := by
  exact prod_range_succ _ k

theorem prefixDen_pos {u : ℕ → ℕ} (hu : ∀ k, 0 < u k) (k : ℕ) :
    0 < prefixDen u k := by
  induction k with
  | zero => simp [prefixDen]
  | succ k ih =>
    rw [prefixDen_succ]
    exact Nat.mul_pos ih (Nat.fib_pos.mpr (hu k))

theorem fib_le_two_pow (n : ℕ) : Nat.fib n ≤ 2 ^ n := by
  have h : Nat.fib (n + 1) ≤ 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.fib_add_two, pow_succ, mul_two]
      exact Nat.add_le_add (Nat.fib_le_fib_succ.trans ih) ih
  exact Nat.fib_le_fib_succ.trans h

theorem prefixDen_le (u : ℕ → ℕ) (k : ℕ) :
    prefixDen u k ≤ 2 ^ (∑ i ∈ range k, u i) := by
  induction k with
  | zero => simp [prefixDen]
  | succ k ih =>
    rw [prefixDen_succ, sum_range_succ, pow_add]
    exact Nat.mul_le_mul ih (fib_le_two_pow (u k))

/-- The same integral numerator works over every field of characteristic zero. -/
theorem prefixDen_clear {u : ℕ → ℕ} (hu : ∀ k, 0 < u k) (k : ℕ)
    {K : Type*} [Field K] [CharZero K] :
    (prefixDen u k : K) * (∑ i ∈ range k, 1 / (Nat.fib (u i) : K)) =
      (prefixNum u k : K) := by
  induction k with
  | zero => simp [prefixNum]
  | succ k ih =>
    have hf : (Nat.fib (u k) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (hu k)).ne'
    rw [prefixDen_succ, sum_range_succ, prefixNum, Nat.cast_mul, Nat.cast_add,
      Nat.cast_mul, mul_add, mul_right_comm, ih, mul_assoc, one_div, mul_inv_cancel₀ hf, mul_one]

theorem prefixDen_exists {u : ℕ → ℕ} (hu : ∀ k, 0 < u k) (k : ℕ) :
    ∃ m : ℕ, ∀ K : Type, ∀ [Field K] [CharZero K],
      (prefixDen u k : K) * (∑ i ∈ range k, 1 / (Nat.fib (u i) : K)) = (m : K) := by
  refine ⟨prefixNum u k, ?_⟩
  intro K _ _
  exact prefixDen_clear hu k

theorem prefixDen_exists_in {u : ℕ → ℕ} (hu : ∀ k, 0 < u k) (k : ℕ)
    {K : Type*} [Field K] [CharZero K] :
    ∃ m : ℕ, (prefixDen u k : K) * (∑ i ∈ range k, 1 / (Nat.fib (u i) : K)) = (m : K) :=
  ⟨prefixNum u k, prefixDen_clear hu k⟩

end Kepler.Fib
