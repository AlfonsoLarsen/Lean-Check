module
public import Measure

@[expose] public section


/-!
# Uniform bounds without a prescribed leading monomial

First handle a fixed nonempty support, allowing either sign of the leading
coefficient. Take the maximum cost over all subsupports of a given finite set.
-/

open Finset
noncomputable section
namespace Seam

def LeadingBound (x y : ℝ) : Prop :=
  ∀ (s : Finset (ℕ × ℕ)) (t : ℕ × ℕ), t ∈ s → (∀ r ∈ s, Before r t) →
    ∃ K : ℕ, ∀ (H : ℕ) (p : ℕ × ℕ → ℤ),
      (∀ r ∈ s, (p r).natAbs ≤ 10^H) → 0 < p t * (-1:ℤ)^degree t →
      1 / (10:ℝ)^(K * (H+1)) ≤ |∑ r ∈ s, (p r:ℝ) * (x^r.1 * y^r.2)|

private lemma maximal_term {s : Finset (ℕ × ℕ)} (hs : s.Nonempty) :
    ∃ t ∈ s, ∀ r ∈ s, Before r t := by
  obtain ⟨u, hu, hmax⟩ := s.exists_max_image Prod.snd hs
  let a := s.filter (fun r => r.2 = u.2)
  have ha : a.Nonempty := ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨t, ht, htop⟩ := a.exists_max_image Prod.fst ha
  obtain ⟨hts, hte⟩ := mem_filter.mp ht
  refine ⟨t, hts, fun r hr => ?_⟩
  rw [Before, Prod.lex_def]
  change r.2 < t.2 ∨ r.2 = t.2 ∧ r.1 ≤ t.1
  rw [hte]
  rcases lt_or_eq_of_le (hmax r hr) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, htop r (mem_filter.mpr ⟨hr, h⟩)⟩

private lemma exact_support (x y : ℝ) (h : LeadingBound x y) (s : Finset (ℕ × ℕ)) :
    ∃ K : ℕ, s.Nonempty → ∀ (H : ℕ) (p : ℕ × ℕ → ℤ),
      (∀ r ∈ s, (p r).natAbs ≤ 10^H) → (∀ r ∈ s, p r ≠ 0) →
      1 / (10:ℝ)^(K * (H+1)) ≤ |∑ r ∈ s, (p r:ℝ) * (x^r.1 * y^r.2)| := by
  by_cases hs : s.Nonempty
  · obtain ⟨t, ht, htop⟩ := maximal_term hs
    obtain ⟨K, hK⟩ := h s t ht htop
    refine ⟨K, fun _ H p hp hn => ?_⟩
    have hne : p t * (-1 : ℤ)^degree t ≠ 0 :=
      mul_ne_zero (hn t ht) (pow_ne_zero _ (by decide))
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hneg' := hK H (fun r => -p r)
        (fun r hr => by simpa only [Int.natAbs_neg] using hp r hr)
        (by rwa [neg_mul, neg_pos])
      simpa only [Int.cast_neg, neg_mul, sum_neg_distrib, abs_neg] using hneg'
    · exact hK H p hp hpos
  · exact ⟨0, fun h' => (hs h').elim⟩

theorem to_bound (x y : ℝ) (h : LeadingBound x y) : PolyBound x y := by
  classical
  choose K hK using exact_support x y h
  intro s
  refine ⟨s.powerset.sup K, fun H p hp hne => ?_⟩
  let a := s.filter (fun r => p r ≠ 0)
  have ha : a.Nonempty := by
    obtain ⟨r, hr, hrp⟩ := hne
    exact ⟨r, mem_filter.mpr ⟨hr, hrp⟩⟩
  have hsub : a ⊆ s := filter_subset _ _
  have hcost : K a ≤ s.powerset.sup K := le_sup (mem_powerset.mpr hsub)
  have heq : (∑ r ∈ a, (p r : ℝ) * (x^r.1 * y^r.2)) =
      ∑ r ∈ s, (p r : ℝ) * (x^r.1 * y^r.2) := by
    refine sum_subset hsub fun r hr hnot => ?_
    have hz : p r = 0 := by
      by_contra hnr
      exact hnot (mem_filter.mpr ⟨hr, hnr⟩)
    simp [hz]
  rw [← heq]
  refine le_trans ?_ (hK a ha H p (fun r hr => hp r (hsub hr))
    (fun _ hr => (mem_filter.mp hr).2))
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hcost))

end Seam

#print axioms Seam.to_bound
