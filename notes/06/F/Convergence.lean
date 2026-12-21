module
public import F.Original

@[expose] public section
namespace Fred
open Filter Topology

theorem original_summable (K : Subfield ℂ) [NumberField K]
    (α : ℂ) (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    {d : ℕ} (hd : 2 ≤ d) (c : ℕ → K)
    (hs : Tendsto (fun h => Real.log (size (c h)) / (d : ℝ)^h) atTop (𝓝 0)) :
    Summable (fun h => (c h : ℂ) * α ^ (d ^ h)) := by
  let A := IntermediateField.adjoin K ({α} : Set ℂ)
  have hx : IsAlgebraic K α := ha.extendScalars (algebraMap ℚ K).injective
  let : FiniteDimensional K A := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  let : FiniteDimensional ℚ A := Module.Finite.trans K A
  let E := A.toSubfield
  let : NumberField E := (show NumberField A from {})
  let x : E := ⟨α,IntermediateField.mem_adjoin_simple_self K α⟩
  let f : K →+* E := algebraMap K A
  have hz : x ≠ 0 := fun h => ha0 (congrArg E.subtype h)
  have ht := series_summable (c := f ∘ c) hz ha1 hd (height_embedding f hd c hs)
  simp only [Subfield.coe_mul,Seam.val_pow] at ht
  exact ht
#print axioms original_summable
end Fred
