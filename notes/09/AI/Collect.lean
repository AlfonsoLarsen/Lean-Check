module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! A finite family of integral elements fits in one finite intermediate field. -/

@[expose] public section
namespace SeamAI

theorem collect {K : Type} [Field K] {ι : Type} [Finite ι] (R : Subfield K) (Y : ι → K)
    (hi : ∀ i, IsIntegral R (Y i)) :
    ∃ L : IntermediateField R K, Module.Finite R L ∧ ∀ i, Y i ∈ L := by
  refine ⟨IntermediateField.adjoin R (Set.range Y), IntermediateField.finiteDimensional_adjoin ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hi i
  · exact fun i => IntermediateField.subset_adjoin R _ (Set.mem_range_self i)

end SeamAI
