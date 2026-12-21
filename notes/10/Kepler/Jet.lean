module

public import Kepler.SimpleJet
public import Kepler.Clear
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Sustitución polinómica y anulación de los primeros coeficientes -/

@[expose] public section

namespace Kepler.Fib

open Polynomial

/-- Sustitución de Y por el polinomio f(X) en el auxiliar rectangular. -/
noncomputable def composed {K : Type} [Field K] {m n : ℕ}
    (P : Fin m → Fin n → K) (f : Polynomial K) : Polynomial K :=
  ∑ i, ∑ j, C (P i j) * X ^ i.val * f ^ j.val

/-- La evaluación de la composición coincide con la evaluación bivariada. -/
theorem eval_composed {K : Type} [Field K] {m n : ℕ}
    (P : Fin m → Fin n → K) (f : Polynomial K) (x : K) :
    eval x (composed P f) = evalAux P x (eval x f) := by
  simp only [composed, evalAux, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

/-- Cada coeficiente de la composición es una forma lineal en P. -/
theorem coeff_composed {K : Type} [Field K] {m n : ℕ}
    (P : Fin m → Fin n → K) (f : Polynomial K) (r : ℕ) :
    (composed P f).coeff r = ∑ i, ∑ j, P i j * (X ^ i.val * f ^ j.val).coeff r := by
  simp only [composed, finsetSum_coeff, mul_assoc, coeff_C_mul]

/-- Los primeros D²B coeficientes se pueden anular simultáneamente dejando
al menos un coeficiente no nulo de la derivada en el mismo intervalo. -/
theorem jet_exists {K : Type} [Field K] [CharZero K] {D B : ℕ}
    (hD : 0 < D) (hB : 0 < B) (f : Polynomial K) :
    ∃ P : Fin (D * B) → Fin (D + 1) → K,
      (∀ r : ℕ, r < D ^ 2 * B → (composed P f).coeff r = 0) ∧
      ∃ r : ℕ, r < D ^ 2 * B ∧
        (composed (dy (D := D) (B := B) P) f).coeff r ≠ 0 := by
  let M (r : Fin (D ^ 2 * B)) (i : Fin (D * B)) (j : Fin (D + 1)) : K :=
    (X ^ i.val * f ^ j.val).coeff r.val
  have hM (r : Fin (D ^ 2 * B)) (i : Fin (D * B)) :
      M r i 0 = if r.val = i.val then 1 else 0 := by
    simp only [M, Fin.val_zero, pow_zero, mul_one, coeff_X_pow]
  obtain ⟨P, _, hP, r, hr⟩ := simple_jet hD hB M hM
  refine ⟨P, ?_, r.val, r.isLt, ?_⟩
  · intro s hs
    rw [coeff_composed]
    exact hP ⟨s, hs⟩
  · rw [coeff_composed]
    exact hr

end Kepler.Fib
