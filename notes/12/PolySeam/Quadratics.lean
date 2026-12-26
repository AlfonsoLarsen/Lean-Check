module

public import PolySeam.Theorem

@[expose] public section

/-! # Four distinct leading coefficients in degree two -/

noncomputable section
namespace PolySeam
open Polynomial

private def quadPoly : Fin 4 → Polynomial ℚ :=
  ![X ^ 2, C 4 * X ^ 2, C 10 * X ^ 2, C (1 / 2) * (X * (X + C 1))]

private def quadValues : Fin 4 → ℕ → ℤ :=
  ![fun n => (n : ℤ) ^ 2,
    fun n => 4 * (n : ℤ) ^ 2,
    fun n => 10 * (n : ℤ) ^ 2,
    fun n => ((n + 1).choose 2 : ℤ)]

private theorem quad_degree (i : Fin 4) : (quadPoly i).natDegree = 2 := by
  fin_cases i
  · exact natDegree_X_pow 2
  · change (C (4 : ℚ) * X ^ 2).natDegree = 2
    rw [natDegree_C_mul (by norm_num), natDegree_X_pow]
  · change (C (10 : ℚ) * X ^ 2).natDegree = 2
    rw [natDegree_C_mul (by norm_num), natDegree_X_pow]
  · change (C (1 / 2 : ℚ) * (X * (X + C 1))).natDegree = 2
    rw [natDegree_C_mul (by norm_num), natDegree_X_mul (X_add_C_ne_zero _), natDegree_X_add_C]

private theorem quad_leading (i : Fin 4) :
    (quadPoly i).leadingCoeff = ![(1 : ℚ), 4, 10, 1 / 2] i := by
  fin_cases i <;> norm_num [quadPoly, leadingCoeff_mul]
  simpa only [map_one] using (leadingCoeff_X_add_C (1 : ℚ))

private theorem quad_injective :
    Function.Injective (fun i => ((quadPoly i).natDegree, (quadPoly i).leadingCoeff)) := by
  intro i j h
  have he := (Prod.mk.inj h).2
  rw [quad_leading, quad_leading] at he
  fin_cases i <;> fin_cases j <;> norm_num at he <;> rfl

private theorem quad_eval (i : Fin 4) (n : ℕ) :
    (quadValues i n : ℚ) = (quadPoly i).eval (n : ℚ) := by
  have ht : (n + 1) * n = 2 * (n + 1).choose 2 := by
    have h := Nat.ascFactorial_eq_factorial_mul_choose' n 2
    simpa only [Nat.ascFactorial_succ, Nat.ascFactorial_zero, add_zero, mul_one,
      Nat.factorial_two, show n + 2 - 1 = n + 1 by omega] using h
  have ht' : ((n : ℚ) + 1) * n = 2 * ((n + 1).choose 2 : ℚ) := by exact_mod_cast ht
  fin_cases i <;> norm_num [quadValues, quadPoly]
  linear_combination -ht' / 2

private theorem quad_pos (i : Fin 4) (n : ℕ) (hn : 0 < n) : 0 < quadValues i n := by
  have ht : 0 < (n + 1).choose 2 := Nat.choose_pos (by omega)
  fin_cases i <;> norm_num [quadValues] <;> positivity

/-- In any fixed base, squares, four times squares, ten times squares and
triangular numbers can all be used in the same polynomial relation test. -/
theorem four_quadratics_algebraic {b : ℕ} (hb : 1 < b) :
    AlgebraicIndependent (Subalgebra.algebraicClosure ℚ ℂ)
      ![(concat (fun n => (n : ℤ) ^ 2) b : ℂ),
        (concat (fun n => 4 * (n : ℤ) ^ 2) b : ℂ),
        (concat (fun n => 10 * (n : ℤ) ^ 2) b : ℂ),
        (concat (fun n => ((n + 1).choose 2 : ℤ)) b : ℂ)] := by
  have h := polynomial_concatenations_algebraic hb quadPoly quadValues
    (fun i => by rw [quad_degree]; decide) (fun i n _ => quad_eval i n) quad_pos quad_injective
  convert h using 1
  funext i
  fin_cases i <;> rfl

/-- The decimal specialization is unconditional. -/
theorem four_quadratics_decimal :
    AlgebraicIndependent (Subalgebra.algebraicClosure ℚ ℂ)
      ![(concat (fun n => (n : ℤ) ^ 2) 10 : ℂ),
        (concat (fun n => 4 * (n : ℤ) ^ 2) 10 : ℂ),
        (concat (fun n => 10 * (n : ℤ) ^ 2) 10 : ℂ),
        (concat (fun n => ((n + 1).choose 2 : ℤ)) 10 : ℂ)] :=
  four_quadratics_algebraic (b := 10) (by decide)

end PolySeam
end

#print axioms PolySeam.four_quadratics_algebraic
#print axioms PolySeam.four_quadratics_decimal
