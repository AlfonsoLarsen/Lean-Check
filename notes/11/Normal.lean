module
public import Setup
public import RealMeasure

@[expose] public section

/-! # Leading monomial, choice of sign and uniformity over all subsupports -/

open Finset
noncomputable section
namespace PowerSeam

def LeadingBound (S : Finset ℕ) : Prop :=
  ∀ (s : Finset (ℕ → ℕ)), Supported S s → ∀ t : ℕ → ℕ, t ∈ s → (∀ r ∈ s, DescLex S r t) →
    ∃ K : ℕ, ∀ (H : ℕ) (p : (ℕ → ℕ) → ℤ),
      (∀ r ∈ s, (p r).natAbs ≤ 10^H) → 0 < p t * (-1:ℤ)^degree S t →
      1 / (10:ℝ)^(K * (H+1)) ≤ |poly S s p digits|

theorem maximal_term (S : Finset ℕ) {s : Finset (ℕ → ℕ)} (hs : s.Nonempty) :
    ∃ t ∈ s, ∀ r ∈ s, DescLex S r t := by
  classical
  induction S using Finset.strongInductionOn generalizing s with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · let m := S.max' hS
      have hm : m ∈ S := Finset.max'_mem S hS
      obtain ⟨u,hu,hmax⟩ := s.exists_max_image (fun e => e m) hs
      let a := s.filter fun e => e m = u m
      have ha : a.Nonempty := ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
      obtain ⟨t,ht,htop⟩ := ih (S.erase m) (erase_ssubset hm) ha
      obtain ⟨hts,htm⟩ := mem_filter.mp ht
      refine ⟨t,hts,fun r hr n hn he => ?_⟩
      rcases lt_or_eq_of_le (show n ≤ m from Finset.le_max' S _ hn) with hlt|heq
      · have hrm : r m = u m := (he m hm hlt).trans htm
        exact htop r (mem_filter.mpr ⟨hr,hrm⟩) n (mem_erase.mpr ⟨hlt.ne,hn⟩)
          (fun j hj => he j (mem_of_mem_erase hj))
      · rw [heq,htm]
        exact hmax r hr
    · obtain ⟨t,ht⟩ := hs
      exact ⟨t,ht,fun _ _ n hn => (hS ⟨n,hn⟩).elim⟩

private lemma exact_support (S : Finset ℕ) (h : LeadingBound S) (s : Finset (ℕ → ℕ)) :
    ∃ K : ℕ, Supported S s → s.Nonempty → ∀ (H : ℕ) (p : (ℕ → ℕ) → ℤ),
      (∀ r ∈ s, (p r).natAbs ≤ 10^H) → (∀ r ∈ s, p r ≠ 0) →
      1 / (10:ℝ)^(K * (H+1)) ≤ |poly S s p digits| := by
  by_cases hss : Supported S s
  · by_cases hs : s.Nonempty
    · obtain ⟨t, ht, htop⟩ := maximal_term S hs
      obtain ⟨K, hK⟩ := h s hss t ht htop
      refine ⟨K, fun _ _ H p hp hn => ?_⟩
      have hne : p t * (-1 : ℤ)^degree S t ≠ 0 :=
        mul_ne_zero (hn t ht) (pow_ne_zero _ (by decide))
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hneg' := hK H (fun r => -p r)
          (fun r hr => by simpa only [Int.natAbs_neg] using hp r hr)
          (by rwa [neg_mul, neg_pos])
        simpa only [poly, Int.cast_neg, neg_mul, sum_neg_distrib, abs_neg] using hneg'
      · exact hK H p hp hpos
    · exact ⟨0, fun _ h' => (hs h').elim⟩
  · exact ⟨0, fun h' => (hss h').elim⟩

theorem to_bound (S : Finset ℕ) (h : LeadingBound S) : Measure S := by
  classical
  choose K hK using exact_support S h
  intro s supp
  refine ⟨s.powerset.sup K, fun H p hp hne => ?_⟩
  let a := s.filter (fun r => p r ≠ 0)
  have ha : a.Nonempty := by
    obtain ⟨r, hr, hrp⟩ := hne
    exact ⟨r, mem_filter.mpr ⟨hr, hrp⟩⟩
  have hsub : a ⊆ s := filter_subset _ _
  have hcost : K a ≤ s.powerset.sup K := le_sup (mem_powerset.mpr hsub)
  have hs : Supported S a := fun r hr => supp r (hsub hr)
  have heq : poly S a p digits = poly S s p digits := by
    refine sum_subset hsub fun r hr hnot => ?_
    have hz : p r = 0 := by
      by_contra hnr
      exact hnot (mem_filter.mpr ⟨hr, hnr⟩)
    simp [hz]
  rw [← heq]
  refine le_trans ?_ (hK a hs ha H p (fun r hr => hp r (hsub hr))
    (fun _ hr => (mem_filter.mp hr).2))
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hcost))

end PowerSeam
end

#print axioms PowerSeam.maximal_term
#print axioms PowerSeam.to_bound
