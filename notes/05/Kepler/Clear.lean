module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Algebraic.Denominator
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Tactic.Ring

/-! Limpieza de denominadores constantes en una familia finita. -/

@[expose] public section

namespace Kepler.Fib

open Finset

/-- Evaluation on a finite rectangular array of coefficients. -/
def evalAux {K : Type} [Field K] {m n : ℕ} (P : Fin m → Fin n → K) (x y : K) : K :=
  ∑ i, ∑ j, P i j * x ^ i.val * y ^ j.val

variable {K : Type} [Field K]

/-- A single positive natural number clears every coefficient of a finite family. -/
theorem clear_finite [NumberField K] {ι : Type} [Finite ι] (f : ι → K) :
    ∃ a : ℕ, 0 < a ∧ ∀ i, IsIntegral ℤ ((a : K) * f i) := by
  let _ := Fintype.ofFinite ι
  let d : ι → ℕ := fun i => Algebra.natDenominator (f i)
  refine ⟨∏ i, d i, ?_, ?_⟩
  · apply Finset.prod_pos
    intro i _
    have hi : IsAlgebraic ℤ (f i) :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ _).mpr (.of_finite ℚ (f i))
    exact Nat.pos_of_ne_zero hi.natDenominator_ne_zero
  · intro i
    rw [← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff]
    exact Finset.dvd_prod_of_mem d (mem_univ i)

/-- A denominator for the coefficients, multiplied by the denominator of the
second argument to the degree bound, clears the value at an integral first argument. -/
theorem clear_eval {m D : ℕ} (P : Fin m → Fin (D + 1) → K) {a d : ℕ} {x y : K}
    (ha : ∀ i j, IsIntegral ℤ ((a : K) * P i j)) (hx : IsIntegral ℤ x)
    (hy : IsIntegral ℤ ((d : K) * y)) :
    IsIntegral ℤ ((a : K) * (d : K) ^ D * evalAux P x y) := by
  unfold evalAux
  simp only [Finset.mul_sum]
  refine IsIntegral.sum _ fun i _ => IsIntegral.sum _ fun j _ => ?_
  have hj : j.val ≤ D := Nat.le_of_lt_succ j.isLt
  have hd : IsIntegral ℤ (d : K) := isIntegral_natCast d
  have heq : (a : K) * (d : K) ^ D * (P i j * x ^ i.val * y ^ j.val) =
      ((a : K) * P i j) * x ^ i.val * ((d : K) * y) ^ j.val * (d : K) ^ (D - j.val) := by
    have hpow : (d : K) ^ D = (d : K) ^ j.val * (d : K) ^ (D - j.val) := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    rw [mul_pow, hpow]
    ring
  rw [heq]
  exact (((ha i j).mul (hx.pow i.val)).mul (hy.pow j.val)).mul (hd.pow (D - j.val))

end Kepler.Fib
