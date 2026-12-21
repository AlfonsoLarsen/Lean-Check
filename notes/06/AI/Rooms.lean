module

public import AI.FieldStep
public import AI.Double

/-! The finite field extension obtained from the two cases for the residues. -/

@[expose] public section
open Polynomial
namespace SeamAI

variable {K : Type} [Field K] {S : Subring K} {B : Subfield K} {X Y Z : K}

def Room (B : Subfield K) (S : Subring K) (X Y Z : K) : Prop :=
  ∃ R : Subfield K, B ≤ R ∧ R.toSubring ≤ S ∧
    ∃ L : IntermediateField (Subfield.closure ((R : Set K) ∪ {X})) K,
      Module.Finite (Subfield.closure ((R : Set K) ∪ {X})) L ∧ Y ∈ L ∧ Z ∈ L

def Free (B : Subfield K) (S : Subring K) (Y : K) : Prop :=
  ∀ p : Polynomial B, p ≠ 0 → aeval Y p ≠ 0 ∧ (aeval Y p)⁻¹ ∈ S

private lemma room_eval (hy : Y ∈ S) (hBS : B.toSubring ≤ S) (hv : Free B S Y)
    (p : Polynomial B) (hp : p ≠ 0) :
    aeval Y p ≠ 0 ∧ aeval Y p ∈ S ∧ (aeval Y p)⁻¹ ∈ S := by
  refine ⟨(hv p hp).1, ?_, (hv p hp).2⟩
  rw [aeval_def, ← eval_map]
  refine Kepler.Moving.eval_mem_subring _ (fun i => ?_) hy
  rw [coeff_map]
  exact hBS (p.coeff i).property

theorem room_free {M D : ℕ}
    (hX : X ≠ 0) (hx : X ∈ S) (htiny : ∀ v ∈ S, X*v ≠ -1)
    (hy : Y ∈ S) (hz : Z ∈ S) (hBS : B.toSubring ≤ S)
    (hv : Free B S Y ∨ Free B S Z)
    (hc : ∃ c : Fin M → Fin D → Fin D → B, (∃ i j k, c i j k ≠ 0) ∧
      (∑ i, ∑ j, ∑ k, (c i j k : K) * X^i.val * Y^j.val * Z^k.val) = 0) :
    Room B S X Y Z := by
  obtain ⟨c,hn,he⟩ := hc
  rcases hv with h | h
  · exact fieldStep hX hx htiny (room_eval hy hBS h) c hn he
  · obtain ⟨i,j,k,hijk⟩ := hn
    have hs : (∑ i, ∑ k, ∑ j, (c i j k : K) * X^i.val * Z^k.val * Y^j.val) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    obtain ⟨R,hBR,hRS,L,hfin,hZ,hY⟩ := fieldStep hX hx htiny (room_eval hz hBS h)
      (fun i k j => c i j k) ⟨i,k,j,hijk⟩ hs
    exact ⟨R,hBR,hRS,L,hfin,hY,hZ⟩

theorem room_double {D₁ D₂ q : ℕ}
    (hbs : B.toSubring ≤ S) (hX : X ≠ 0) (hx : X ∈ S)
    (htiny : ∀ v ∈ S, X*v ≠ -1)
    (h₁ : ∃ c : Fin (D₁*q) → Fin D₁ → B, (∃ i j, c i j ≠ 0) ∧
      (∑ i, ∑ j, (c i j : K) * X^i.val * Y^j.val) = 0)
    (h₂ : ∃ c : Fin (D₂*q) → Fin D₂ → B, (∃ i j, c i j ≠ 0) ∧
      (∑ i, ∑ j, (c i j : K) * X^i.val * Z^j.val) = 0) :
    Room B S X Y Z := by
  have h1 := integral_grid_relation hbs hX hx htiny h₁
  have h2 := integral_grid_relation hbs hX hx htiny h₂
  exact ⟨B,le_rfl,hbs,_,IntermediateField.finiteDimensional_adjoin_pair h1 h2,
    IntermediateField.mem_adjoin_pair_left _ _ _, IntermediateField.mem_adjoin_pair_right _ _ _⟩

end SeamAI
