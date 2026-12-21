module

public import AI.FreeSet
public import AI.Double

/-! Any number of free coordinates may be adjoined before evaluating the grid.
A surviving coefficient gives an integral equation for each remaining coordinate. -/

@[expose] public section
open MvPolynomial
namespace SeamAI
noncomputable section

variable {K : Type} [Field K] {S : Subring K} {X Y : K} {B : Subfield K}
    {M D : ℕ} {ι : Type} {Z : ι → K}

theorem baseSet_small (hBS : B.toSubring ≤ S) (hz : ∀ i, Z i ∈ S)
    (hv : FreeSet B S Z) : (baseSet B Z).toSubring ≤ S := by
  have hle : baseSet B Z ≤ (IntermediateField.adjoin B (Set.range Z)).toSubfield := by
    apply Subfield.closure_le.mpr
    rintro x (hx | hx)
    · exact (IntermediateField.adjoin B (Set.range Z)).algebraMap_mem (⟨x,hx⟩ : B)
    · exact IntermediateField.subset_adjoin B (Set.range Z) hx
  intro x hx
  obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_range_iff B Z x).mp (hle hx)
  by_cases hq : q = 0
  · simpa only [hq, map_zero, div_zero] using S.zero_mem
  rw [div_eq_mul_inv]
  refine S.mul_mem ?_ (hv q hq).2
  clear hx
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact hBS c.property
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact S.mul_mem hp (hz i)

private theorem many_grid (hX : X ≠ 0) (hx : X ∈ S) (htiny : ∀ v ∈ S, X*v ≠ -1)
    (hBS : B.toSubring ≤ S) (a : Fin M → Fin D → B)
    (ha : ∃ i j, a i j ≠ 0) (he : (∑ i, ∑ j, (a i j : K)*X^i.val*Y^j.val) = 0) :
    IsIntegral (Subfield.closure ((B : Set K) ∪ {X})) Y := by
  obtain ⟨i,j,hij⟩ := ha
  have hle : M ≤ D*M := Nat.le_mul_of_pos_left M (Nat.zero_lt_of_lt j.isLt)
  let f := Fin.castLEEmb hle
  let c := fun (k : Fin (D*M)) l => if hk : k.val < M then a ⟨k.val,hk⟩ l else 0
  have hc (k : Fin M) l : c (f k) l = a k l := dite_eq_left k.isLt
  refine integral_grid_relation hBS hX hx htiny
    ⟨c, ⟨f i, j, by rw [hc]; exact hij⟩, ?_⟩
  refine Eq.trans (Eq.symm (Fintype.sum_of_injective f f.injective _ _ ?_ ?_)) he
  · intro k hk
    have hnot : ¬ k.val < M := fun ht => hk ⟨⟨k.val,ht⟩,rfl⟩
    simp [c,hnot]
  · intro k
    simp only [hc]
    rfl

variable [Fintype ι] [DecidableEq ι]

private def many_exp (k : ι → Fin D) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun l => (k l).val)

omit [DecidableEq ι] in
private theorem many_exp_inj :
    Function.Injective (many_exp (D := D) (ι := ι)) := by
  intro k k' h
  have hh := Finsupp.equivFunOnFinite.symm.injective h
  exact funext fun i => Fin.ext (congrFun hh i)

private theorem many_eval (hv : FreeSet B S Z)
    (c : (ι → Fin D) → B) (k : ι → Fin D) (hc : c k ≠ 0) :
    ∑ i, (c i : K) * (∏ l, Z l ^ (i l).val) ≠ 0 := by
  let p : MvPolynomial ι B := ∑ i, monomial (many_exp i) (c i)
  have hp : p ≠ 0 := by
    intro h
    have he := congrArg (fun p : MvPolynomial ι B => p.coeff (many_exp k)) h
    simp only [p, coeff_sum, coeff_monomial, many_exp_inj.eq_iff,
      Fintype.sum_ite_eq] at he
    exact hc he
  have he : aeval Z p = ∑ i, (c i : K) * (∏ l, Z l ^ (i l).val) := by
    simp only [p,map_sum,aeval_monomial]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.prod_fintype _ _ (by simp)]
    rfl
  exact he ▸ (hv p hp).1

theorem many_field (hX : X ≠ 0) (hx : X ∈ S) (htiny : ∀ v ∈ S, X*v ≠ -1)
    (hBS : B.toSubring ≤ S) (hz : ∀ i, Z i ∈ S) (hv : FreeSet B S Z)
    (c : Fin M → Fin D → (ι → Fin D) → B) (hc : ∃ i j k, c i j k ≠ 0)
    (he : (∑ i, ∑ j, ∑ k, (c i j k : K)*X^i.val*Y^j.val*(∏ l, Z l ^ (k l).val)) = 0) :
    IsIntegral (Subfield.closure ((baseSet B Z : Set K) ∪ {X})) Y := by
  let R := baseSet B Z
  have hb : B ≤ R := fun _ h => Subfield.subset_closure (Or.inl h)
  have hZ (i : ι) : Z i ∈ R := Subfield.subset_closure (Or.inr (Set.mem_range_self i))
  let a : Fin M → Fin D → R := fun i j =>
    ⟨∑ k, (c i j k : K) * (∏ l, Z l ^ (k l).val),
      R.sum_mem fun k _ => R.mul_mem (hb (c i j k).property)
        (R.prod_mem fun l _ => R.pow_mem (hZ l) _)⟩
  refine many_grid hX hx htiny (baseSet_small hBS hz hv) a ?_ ?_
  · obtain ⟨i,j,k,hijk⟩ := hc
    exact ⟨i,j, fun heq => many_eval hv (c i j) k hijk
      (congrArg (fun t : R => (t : K)) heq)⟩
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_) he
    simp only [a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

end
end SeamAI
