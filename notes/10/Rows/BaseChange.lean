module
public import AI.Obstruction
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Adjoin.Basic

@[expose] public section
namespace RowAI

/-- A single finite spanning set for the compositum with any larger base. -/
theorem base_spanning {K : Type} [Field K] (B : Subfield K) (T : IntermediateField B K)
    [Module.Finite B T] :
    ∃ s : Finset K, (∀ x ∈ s, x ∈ T) ∧ ∀ (F : Subfield K), B ≤ F →
      ∀ y ∈ Subfield.closure ((T.toSubfield : Set K) ∪ (F : Set K)),
        y ∈ Submodule.span F (s : Set K) := by
  classical
  let b := Module.finBasis B T
  let g := fun i => (b i).val
  let s := Finset.univ.image g
  refine ⟨s, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (b i).property
  intro F hBF y hy
  let : Algebra B F := (Subfield.inclusion hBF).toAlgebra
  let : IsScalarTower B F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have halg : ∀ x ∈ (T : Set K), IsAlgebraic F x := by
    intro x hx
    have hint : IsIntegral B x := (Algebra.IsIntegral.isIntegral (⟨x,hx⟩ : T)).map T.val
    exact (show IsIntegral F x from hint.tower_top).isAlgebraic
  have hsub : Subfield.closure ((T.toSubfield : Set K) ∪ (F : Set K)) ≤
      (IntermediateField.adjoin F (T : Set K)).toSubfield := by
    apply Subfield.closure_le.mpr
    rintro x (hx|hx)
    · exact IntermediateField.subset_adjoin F _ hx
    · exact (IntermediateField.adjoin F (T : Set K)).algebraMap_mem (⟨x,hx⟩ : F)
  have hh : y ∈ (IntermediateField.adjoin F (T : Set K)).toSubalgebra.toSubmodule := hsub hy
  rw [IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg] at hh
  have he : (s : Set K) = Set.range g := by simp [s]
  rw [he]
  exact (show (Algebra.adjoin F (T : Set K)).toSubmodule = Submodule.span F (Set.range g)
    from T.toSubalgebra.adjoin_eq_span_basis F b) ▸ hh

end RowAI
