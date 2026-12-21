module

public import AI.Inverse
public import AI.Data
public import AI.Orbit

/-! The same truncated spanning set controls every state of the short window. -/

@[expose] public section
open Seam
namespace SeamAI

variable {E : Subfield ℂ} [NumberField E] {α : E} {u : ℕ → ℕ}
  {σ : ℕ → E} {A b : ℕ} {F : MvPolynomial (Fin 2) ℚ} {U : Ultrafilter ℕ}

theorem jet_return (h : Input E α u σ A b F) (g : Frame U u)
    {L d N : ℕ} {κ : Type} {f : κ → H U E} (hf : ∀ i, f i ∈ S g E)
    (hjet : ∀ p q : ℕ, p+q ≤ d → JetSpan (subK g E) (S g E) (scale U α u (b^L)) N f
      ((orbit U α u σ L 0)^p * (orbit U α u σ L 1)^q)) :
    ∀ p q : ℕ, p+q ≤ d → JetSpan (subK g E) (S g E) (scale U α u (b^L)) N f
      ((orbit U α u σ 0 0)^p * (orbit U α u σ 0 1)^q) := by
  have hb0 : 0 < b := lt_of_lt_of_le (by decide : 0 < 2) h.hb
  have aux (i : ℕ) (hi : i ≤ L) :
      ∀ p q : ℕ, p+q ≤ d → JetSpan (subK g E) (S g E) (scale U α u (b^L)) N f
        ((orbit U α u σ i 0)^p * (orbit U α u σ i 1)^q) := by
    induction hi using Nat.decreasingInduction with
    | self => exact hjet
    | of_succ i hi ih =>
      obtain ⟨c,hc,_,hx⟩ := grid_atom (L := L) (i := i) g h.ha h.hb h.hl (by omega)
      obtain ⟨j,hstep⟩ := orbit_step U α u h.hs i
      exact jetSpan_inverse (B := subK g E) (R_le_S g) (scale_S g h.ha1 _) hf
        (orbit_mem g h.ha1 h.hs i) (orbit_mem g h.ha1 h.hs (i+1)) j hstep
        (Nat.mul_pos (pow_pos (hb0.trans h.hab) _) (pow_pos hb0 _)) hc hx ih
  exact aux 0 (Nat.zero_le _)

end SeamAI
