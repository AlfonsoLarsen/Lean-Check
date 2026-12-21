module

public import Star.GridStable
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Converting a relation between two prefixes and the scale to a finite extension.
The coefficients from the first prefix have order zero, so different powers
of the scale cannot cancel. -/

@[expose] public section
open Kepler.Moving Polynomial
namespace SeamAI
noncomputable section

variable {K : Type} [Field K] {S : Subring K} {X V1 V2 : K} {C : Subfield K}
  {M D : ℕ}

private def fsPoly {R : Type} [Field R] (c : Fin M → R) : Polynomial R :=
  ∑ i, Polynomial.C (c i) * Polynomial.X ^ i.val

private lemma fsPoly_ne {R : Type} [Field R] {c : Fin M → R}
    (i : Fin M) (hc : c i ≠ 0) : fsPoly c ≠ 0 := by
  intro h
  apply hc
  have h' := congrArg (fun p : Polynomial R => p.coeff i.val) h
  simpa [fsPoly, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using h'

private lemma fsPoly_eval (C : Subfield K) (c : Fin M → C) (x : K) :
    aeval x (fsPoly c) = ∑ i, (c i : K) * x ^ i.val := by
  simp only [fsPoly, map_sum, map_mul, map_pow, aeval_C, aeval_X]
  rfl

private lemma fsField_le
    (hv : ∀ p : Polynomial C, p ≠ 0 →
      aeval V1 p ≠ 0 ∧ aeval V1 p ∈ S ∧ (aeval V1 p)⁻¹ ∈ S) :
    (IntermediateField.adjoin C ({V1} : Set K)).toSubfield.toSubring ≤ S := by
  intro x hx
  obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_simple_iff C x).mp hx
  by_cases hp : p = 0
  · simpa only [hp, map_zero, zero_div] using S.zero_mem
  by_cases hq : q = 0
  · simpa only [hq, map_zero, div_zero] using S.zero_mem
  rw [div_eq_mul_inv]
  exact S.mul_mem (hv p hp).2.1 (hv q hq).2.2

private lemma fsTiny_eval {R : Subfield K} (hR : R.toSubring ≤ S)
    (hX : X ≠ 0) (hx : X ∈ S) (htiny : ∀ v ∈ S, X*v ≠ -1)
    (p : Polynomial R) (hp : p ≠ 0) : aeval X p ≠ 0 := by
  let f := p.map (algebraMap R K)
  have hf : f ≠ 0 := (Polynomial.map_ne_zero hp)
  have hc (i : ℕ) : f.coeff i ∈ R.toSubring := by
    rw [show f = _ from rfl, Polynomial.coeff_map]
    exact (p.coeff i).property
  obtain ⟨i,_,_,hi⟩ := initial_poly hR (fun _ ha _ => hR (R.inv_mem ha)) hx
    (b := 1) (by decide) f hc (Polynomial.support_nonempty.mpr hf)
  have h := Seam.initial_ne_zero hi hX htiny
  rw [pow_one] at h
  simpa only [f, Polynomial.eval_map, Polynomial.aeval_def] using h

/-- A nonzero polynomial relation in X,V1,V2 yields a finite field containing
both prefixes over R(X), with C ⊆ R ⊆ S and R generated over C by V1. -/
theorem fieldStep (hX : X ≠ 0) (hx : X ∈ S) (htiny : ∀ v ∈ S, X*v ≠ -1)
    (hv : ∀ p : Polynomial C, p ≠ 0 →
      aeval V1 p ≠ 0 ∧ aeval V1 p ∈ S ∧ (aeval V1 p)⁻¹ ∈ S)
    (c : Fin M → Fin D → Fin D → C) (hc : ∃ i j k, c i j k ≠ 0)
    (he : ∑ i, ∑ j, ∑ k, (c i j k : K) * X^i.val * V1^j.val * V2^k.val = 0) :
    ∃ (R : Subfield K), C ≤ R ∧ R.toSubring ≤ S ∧
      ∃ L : IntermediateField (Subfield.closure ((R : Set K) ∪ {X})) K,
        Module.Finite (Subfield.closure ((R : Set K) ∪ {X})) L ∧ V1 ∈ L ∧ V2 ∈ L := by
  let R := (IntermediateField.adjoin C ({V1} : Set K)).toSubfield
  have hCR : C ≤ R := by
    intro x hx'
    exact (IntermediateField.adjoin C ({V1} : Set K)).algebraMap_mem (⟨x,hx'⟩ : C)
  have h1 : V1 ∈ R := IntermediateField.mem_adjoin_simple_self C V1
  have hR : R.toSubring ≤ S := fsField_le hv
  refine ⟨R,hCR,hR,?_⟩
  let B := Subfield.closure ((R : Set K) ∪ {X})
  have hRB : R ≤ B := fun x hx' => Subfield.subset_closure (Or.inl hx')
  have hXB : X ∈ B := Subfield.subset_closure (Or.inr (Set.mem_singleton X))
  let a : Fin D → Fin M → R := fun k i =>
    ⟨∑ j, (c i j k : K) * V1 ^ j.val,
      R.sum_mem fun j _ => R.mul_mem (hCR (c i j k).property) (R.pow_mem h1 _)⟩
  let b : Fin D → B := fun k =>
    ⟨∑ i, (a k i : K) * X ^ i.val,
      B.sum_mem fun i _ => B.mul_mem (hRB (a k i).property) (B.pow_mem hXB _)⟩
  have halg : IsAlgebraic B V2 := by
    refine ⟨fsPoly b, ?_, ?_⟩
    · obtain ⟨i,j,k,hijk⟩ := hc
      have ha : a k i ≠ 0 := by
        have h := (hv _ (fsPoly_ne (c := fun l => c i l k) j hijk)).1
        rw [fsPoly_eval] at h
        exact fun hz => h (congrArg (fun u : R => (u : K)) hz)
      have h := fsTiny_eval hR hX hx htiny _ (fsPoly_ne i ha)
      rw [fsPoly_eval] at h
      exact fsPoly_ne k (fun hz => h (congrArg (fun u : B => (u : K)) hz))
    rw [fsPoly_eval]
    change (∑ k, (∑ i, (∑ j, (c i j k : K) * V1 ^ j.val) * X ^ i.val) * V2 ^ k.val) = 0
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  let L := IntermediateField.adjoin B ({V2} : Set K)
  exact ⟨L, IntermediateField.adjoin.finiteDimensional halg.isIntegral,
    L.algebraMap_mem (⟨V1,hRB h1⟩ : B), IntermediateField.mem_adjoin_simple_self B V2⟩

end
end SeamAI
