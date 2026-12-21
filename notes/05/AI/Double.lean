module

public import Star.GridStable
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Two exact auxiliary equations over the grid yield a common finite extension. -/

@[expose] public section
open Kepler.Moving
namespace SeamAI

variable {K : Type} [Field K] {S : Subring K} {B : Subfield K}
  {X V V₁ V₂ : K} {D q : ℕ}

open Polynomial in
private lemma coeff_finGrid {K' : Type} [Field K'] {n : ℕ} (b : Fin n → K') (i : Fin n) :
    (∑ j : Fin n, monomial j.val (b j)).coeff i.val = b i := by
  simp only [finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [show i.val ≠ j.val from fun h => hji (Fin.ext h.symm)]
  · exact fun h => (h (Finset.mem_univ _)).elim

private lemma double_column_nonzero (hbs : B.toSubring ≤ S) (hX : X ≠ 0)
    (hx : X ∈ S) (htiny : ∀ v ∈ S, X*v ≠ -1)
    {n : ℕ} (b : Fin n → B) (hb : ∃ i, b i ≠ 0) :
    ∑ i, (b i : K) * X^i.val ≠ 0 := by
  let p : Polynomial K := ∑ i, Polynomial.monomial i.val (b i : K)
  have hm (k : ℕ) : p.coeff k ∈ B.toSubring := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    refine B.toSubring.sum_mem fun i _ => ?_
    split
    · exact (b i).property
    · exact B.zero_mem
  obtain ⟨i, hi⟩ := hb
  have hcoeff : p.coeff i.val ≠ 0 := by
    rw [show p.coeff i.val = (b i : K) from coeff_finGrid (fun j => (b j : K)) i]
    exact fun h => hi (Subtype.ext h)
  obtain ⟨_, _, _, hinit⟩ := initial_poly hbs (fun _ ha _ => hbs (B.inv_mem ha))
    hx Nat.one_pos p hm ⟨i.val, Polynomial.mem_support_iff.mpr hcoeff⟩
  simpa only [p, pow_one, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using
    Seam.initial_ne_zero hinit hX htiny

theorem integral_grid_relation (hbs : B.toSubring ≤ S) (hX : X ≠ 0) (hx : X ∈ S)
    (htiny : ∀ v ∈ S, X*v ≠ -1)
    (h : ∃ c : Fin (D*q) → Fin D → B, (∃ i j, c i j ≠ 0) ∧
      (∑ i, ∑ j, (c i j : K) * X^i.val * V^j.val) = 0) :
    IsIntegral (Subfield.closure ((B : Set K) ∪ {X})) V := by
  obtain ⟨c, ⟨i, j, hij⟩, hz⟩ := h
  let F := Subfield.closure ((B : Set K) ∪ {X})
  have hXF : X ∈ F := Subfield.subset_closure (Or.inr (Set.mem_singleton _))
  have hBF : B ≤ F := fun _ ha => Subfield.subset_closure (Or.inl ha)
  let b : Fin D → F := fun j =>
    ⟨∑ i, (c i j : K) * X^i.val, F.toSubring.sum_mem fun i _ =>
      F.mul_mem (hBF (c i j).property) (F.pow_mem hXF _)⟩
  have hbj : b j ≠ 0 := by
    intro h0
    exact double_column_nonzero hbs hX hx htiny (fun i => c i j) ⟨i,hij⟩
      (congrArg (fun x : F => (x : K)) h0)
  refine isAlgebraic_iff_isIntegral.mp
    ⟨∑ j, Polynomial.monomial j.val (b j), ?_, ?_⟩
  · intro hp
    apply hbj
    rw [← coeff_finGrid b j, hp, Polynomial.coeff_zero]
  · rw [Finset.sum_comm] at hz
    simp only [map_sum, Polynomial.aeval_monomial]
    change (∑ j, (∑ i, (c i j : K) * X^i.val) * V^j.val) = 0
    simpa only [Finset.sum_mul] using hz

/-- Both coordinates can be adjoined in a single finite extension. -/
theorem double_finite (hbs : B.toSubring ≤ S) (hX : X ≠ 0) (hx : X ∈ S)
    (htiny : ∀ v ∈ S, X*v ≠ -1)
    (h₁ : ∃ c : Fin (D*q) → Fin D → B, (∃ i j, c i j ≠ 0) ∧
      (∑ i, ∑ j, (c i j : K) * X^i.val * V₁^j.val) = 0)
    (h₂ : ∃ c : Fin (D*q) → Fin D → B, (∃ i j, c i j ≠ 0) ∧
      (∑ i, ∑ j, (c i j : K) * X^i.val * V₂^j.val) = 0) :
    ∃ L : IntermediateField (Subfield.closure ((B : Set K) ∪ {X})) K,
      Module.Finite (Subfield.closure ((B : Set K) ∪ {X})) L ∧ V₁ ∈ L ∧ V₂ ∈ L := by
  have h1 := integral_grid_relation hbs hX hx htiny h₁
  have h2 := integral_grid_relation hbs hX hx htiny h₂
  exact ⟨_, IntermediateField.finiteDimensional_adjoin_pair h1 h2,
    IntermediateField.mem_adjoin_pair_left _ _ _, IntermediateField.mem_adjoin_pair_right _ _ _⟩

end SeamAI
