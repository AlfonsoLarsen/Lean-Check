module
public import Rows.BaseChange
public import Rows.Reach

/-! Stabilization of the number of generators needed at arbitrary precision. -/
@[expose] public section
open Filter Kepler.Moving Star SeamAI
namespace RowAI
noncomputable section

variable {K : Type} [Field K] {S : Subring K} {X : K}

private lemma reach_nonempty (htiny : ∀ v ∈ S, X*v ≠ -1)
    {F : Subfield K} {s : Finset K} (h : Reach F S X (s : Set K) 1) : s.Nonempty := by
  by_contra! hs
  obtain ⟨z,hz,hz'⟩ := h 1
  rw [hs,Finset.coe_empty,Submodule.span_empty,Submodule.mem_bot] at hz
  rw [hz, sub_zero] at hz'
  obtain ⟨v,hv,he⟩ := hz'
  rw [pow_one] at he
  exact htiny (-v) (S.neg_mem hv) (by rw [mul_neg,← he])

/-- A single minimal family works beyond one cut. No one of its elements can
be approximated by the others, even after an arbitrary later base change. -/
theorem stable_family [DecidableEq K] (htiny : ∀ v ∈ S, X*v ≠ -1)
    (B : Subfield K) (T : IntermediateField B K) [Module.Finite B T]
    (F : ℕ → Subfield K) (m : ℕ) (hB : F m = B) (hmono : Monotone F)
    (hp : ∀ j, m ≤ j → ∀ c ∈ F j, ∃ k : ℕ, X^k*c ∈ S) :
    ∃ s : Finset K, s.Nonempty ∧ (∀ x ∈ s, x ∈ T) ∧
      ∀ᶠ L : ℕ in atTop, m ≤ L ∧
        (∀ y ∈ Subfield.closure ((T.toSubfield : Set K) ∪ (F L : Set K)),
          Reach (F L) S X (s : Set K) y) ∧
        ∀ J, L ≤ J → ∀ a ∈ s, ¬ Reach (F J) S X ((s.erase a) : Set K) a := by
  classical
  obtain ⟨v,hv,hspan⟩ := base_spanning B T
  let good := fun n : ℕ => ∃ (s : Finset K) (l : ℕ), m ≤ l ∧ (∀ x ∈ s, x ∈ T) ∧
    (∀ x ∈ T, Reach (F l) S X (s : Set K) x) ∧ s.card = n
  have ex : ∃ n, good n := by
    refine ⟨v.card,v,m,le_rfl,hv,?_,rfl⟩
    intro x hx
    exact Reach.of_span (hspan (F m) hB.ge x (Subfield.subset_closure (Or.inl hx)))
  obtain ⟨s,l,hl,hs,hreach,hcard⟩ := Nat.find_spec ex
  refine ⟨s,reach_nonempty htiny (hreach 1 T.one_mem),hs,?_⟩
  filter_upwards [eventually_ge_atTop l] with L hL
  have hm := hl.trans hL
  refine ⟨hm,?_,?_⟩
  · intro y hy
    have hz := hspan (F L) (hB.ge.trans (hmono hm)) y hy
    apply (Reach.of_span (S:=S) (X:=X) hz).lift le_rfl (hp L hm)
    intro x hx
    exact (hreach x (hv x hx)).lift (hmono hL) (hp L hm)
      (fun _ h => Reach.of_span (Submodule.subset_span h))
  · intro J hJ a ha hred
    have hnj : (s.erase a).card < Nat.find ex := by
      rw [← hcard]
      exact Finset.card_erase_lt_of_mem ha
    apply Nat.find_min ex hnj
    refine ⟨s.erase a,J,hm.trans hJ,fun x hx => hs x (Finset.mem_of_mem_erase hx),?_,rfl⟩
    intro y hy
    apply (hreach y hy).lift (hmono (hL.trans hJ)) (hp J (hm.trans hJ))
    intro x hx
    by_cases h : x = a
    · exact h.symm ▸ hred
    · exact Reach.of_span (Submodule.subset_span (Finset.mem_erase.mpr ⟨h,hx⟩))

end
end RowAI
