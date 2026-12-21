module

public import Star.GridStable
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! The free residue coordinates and the field that they generate. -/

@[expose] public section
open MvPolynomial
namespace SeamAI
noncomputable section

variable {K : Type} [Field K] {ι : Type}

def FreeSet (B : Subfield K) (S : Subring K) (Z : ι → K) : Prop :=
  ∀ p : MvPolynomial ι B, p ≠ 0 → aeval Z p ≠ 0 ∧ (aeval Z p)⁻¹ ∈ S

def baseSet (B : Subfield K) (Z : ι → K) : Subfield K :=
  Subfield.closure ((B : Set K) ∪ Set.range Z)

end
end SeamAI
