module

public import F.Main
public import F.Example

/-! An explicit simultaneous example, with no coefficient growth or
nonvanishing hypotheses left to check. -/

@[expose] public section
namespace Fred

/-- The values of the non-Mahler series of F.Example at the same algebraic argument
are algebraically independent as the exponent base ranges over all integers ≥ 2. -/
theorem square_algebraic {α : ℂ} (ha : IsAlgebraic ℚ α)
    (hz : α ≠ 0) (hb : ‖α‖ < 1) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun d : {d : ℕ // 2 ≤ d} => ∑' n : ℕ, (2:ℂ)^(n^2) * α^(d.val^n)) := by
  let A := IntermediateField.adjoin ℚ ({α} : Set ℂ)
  let : FiniteDimensional ℚ A := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  let E := A.toSubfield
  let : NumberField E := (show NumberField A from {})
  let x : E := ⟨α,IntermediateField.mem_adjoin_simple_self ℚ α⟩
  have hx : x ≠ 0 := fun e => hz (congrArg E.subtype e)
  have h := nishioka hx hb (fun _ n => (2:E)^(n^2))
    (fun _ n => pow_ne_zero _ (by norm_num)) (fun d => square_height E d.property)
  have htwo : ((2 : E) : ℂ) = 2 := map_ofNat E.subtype 2
  simpa only [Seam.val_pow,htwo] using h

/-- A concrete countable family of real-valued numbers viewed in ℂ. -/
theorem square_half :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun d : {d : ℕ // 2 ≤ d} => ∑' n : ℕ, (2:ℂ)^(n^2) / 2^(d.val^n)) := by
  have ha : IsAlgebraic ℚ ((1:ℂ)/2) :=
    by simpa using (isAlgebraic_algebraMap (A := ℂ) ((1:ℚ)/2))
  have h := square_algebraic ha (by norm_num) (by norm_num)
  simpa only [one_mul,inv_pow,div_eq_mul_inv] using h

#print axioms square_algebraic
#print axioms square_half

end Fred
