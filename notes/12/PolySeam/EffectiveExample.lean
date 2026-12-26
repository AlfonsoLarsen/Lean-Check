module
public import PolySeam.Effective

@[expose] public section
/-! # Effective specialization to squares and triangular numbers

The declared pair is indexed by Booleans. False selects squares and true
selects triangular numbers. Both start at the first positive input.
-/
namespace PolySeam

open Polynomial

namespace SquareTriangle

def coeffs (i : Bool) (j : ℕ) : ℚ :=
  if i then (if j = 1 ∨ j = 2 then 1/2 else 0) else if j = 2 then 1 else 0

def code (b D : ℕ) := effectiveCode b D (fun _ : Bool => 2) coeffs

def digits (i : Bool) (n : ℕ) : ℤ :=
  if i then ((n+1).choose 2 : ℤ) else (n:ℤ)^2

noncomputable section

private def poly (i : Bool) : Polynomial ℚ :=
  if i then C (1/2) * (X * (X + C 1)) else X^2

private theorem degree (i : Bool) : (poly i).natDegree = 2 := by
  cases i
  · exact natDegree_X_pow 2
  · change (C (1/2:ℚ) * (X * (X + C 1))).natDegree = 2
    rw [natDegree_C_mul (by norm_num), natDegree_X_mul (X_add_C_ne_zero _), natDegree_X_add_C]

private theorem coefficients (i : Bool) (j : ℕ) : (poly i).coeff j = coeffs i j := by
  cases i
  · simp [poly,coeffs,coeff_X_pow]
  · change (C (1/2:ℚ) * (X * (X + C 1))).coeff j = _
    rw [mul_add, ← sq, map_one, mul_one, coeff_C_mul, coeff_add, coeff_X_pow, coeff_X]
    by_cases h : j = 1
    · norm_num [coeffs,h]
    by_cases h' : j = 2
    · norm_num [coeffs,h']
    simp [coeffs,h,h']

private theorem injective :
    Function.Injective (fun i => ((poly i).natDegree, (poly i).leadingCoeff)) := by
  intro i j h
  have he := (Prod.mk.inj h).2
  rw [leadingCoeff,leadingCoeff,degree,degree,coefficients,coefficients] at he
  cases i <;> cases j <;> norm_num [coeffs] at he <;> rfl

private theorem eval_digits (i : Bool) (n : ℕ) :
    (poly i).eval (n:ℚ) = (digits i n:ℚ) := by
  have ht : (n + 1) * n = 2 * (n + 1).choose 2 := by
    have h := Nat.ascFactorial_eq_factorial_mul_choose' n 2
    simpa only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, add_zero, mul_one,
      Nat.factorial_two, show n + 2 - 1 = n + 1 by omega] using h
  have ht' : ((n:ℚ) + 1) * n = 2 * ((n + 1).choose 2 : ℚ) := by exact_mod_cast ht
  cases i <;> norm_num [poly,digits]
  linear_combination ht' / 2

/-- This bound is the output of the general algorithm, with no optimization
specific to this pair. -/
theorem measure {b : ℕ} (hb : 1 < b) (D : ℕ) (R : MvPolynomial Bool ℤ) (H : ℝ)
    (hne : R ≠ 0) (hD : R.totalDegree ≤ D) (hH : 2 ≤ H)
    (hc : ∀ m, |(R.coeff m:ℝ)| ≤ H) :
    1 / H ^ (code b D).value < |MvPolynomial.aeval (fun i => concat (digits i) b) R| := by
  have h := polynomialConcat_measure_effective hb poly (by simp [degree])
    (fun i n hn => ⟨digits i n, by
      have ht : 0 < (n+1).choose 2 := Nat.choose_pos (by omega)
      cases i <;> norm_num [digits] <;> positivity, eval_digits i n⟩) injective D R H hne hD hH hc
  have he : (fun i => polynomialConcat b (poly i)) = (fun i => concat (digits i) b) := by
    funext i
    unfold polynomialConcat
    congr 1
    funext n
    simp [eval_digits]
  rw [he, show (fun i => (poly i).natDegree) = _ from funext degree,
    show (fun i j => (poly i).coeff j) = _ from funext (fun i => funext (coefficients i))] at h
  exact h

end
end SquareTriangle
end PolySeam

#print axioms PolySeam.SquareTriangle.measure

