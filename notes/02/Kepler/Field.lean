module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! A single real number field for the putatively algebraic sum and Binet's constants. -/

@[expose] public section

namespace Kepler.Fib

open IntermediateField

/-- The two generators are integral over ℚ, and the inverse of the golden ratio
belongs to their field by the formula for the golden ratio. -/
theorem field_of_sum (S : ℝ) (hs : IsAlgebraic ℚ S) :
    ∃ K : Subfield ℝ, NumberField K ∧ S ∈ K ∧ Real.sqrt 5 ∈ K ∧ Real.goldenRatio⁻¹ ∈ K := by
  have h5 : IsIntegral ℚ (Real.sqrt 5) := by
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    simpa using (isIntegral_natCast (R := ℚ) (B := ℝ) 5)
  let F := IntermediateField.adjoin ℚ ({S, Real.sqrt 5} : Set ℝ)
  have : FiniteDimensional ℚ F := finiteDimensional_adjoin_pair hs.isIntegral h5
  have hF : NumberField F := {}
  have hS : S ∈ F.toSubfield := mem_adjoin_pair_left ℚ S (Real.sqrt 5)
  have hsqrt : Real.sqrt 5 ∈ F.toSubfield := mem_adjoin_pair_right ℚ S (Real.sqrt 5)
  refine ⟨F.toSubfield, hF, hS, hsqrt, ?_⟩
  exact F.toSubfield.inv_mem
    (F.toSubfield.div_mem (F.toSubfield.add_mem F.toSubfield.one_mem hsqrt)
      (by simp))

end Kepler.Fib
