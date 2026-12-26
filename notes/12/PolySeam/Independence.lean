module
public import PolySeam.Bounds
public import PolySeam.CutError
public import PolySeam.Den
public import PolySeam.GapBound
public import PolySeam.Selection
public import PolySeam.Transfer
public import PolySeam.Window

@[expose] public section
/-! # Algebraic independence from separation in two asymptotic coordinates -/
noncomputable section
namespace PolySeam
open Filter Topology Finset
variable {ι : Type} {b : ℕ}

theorem stream_independent_finite [Fintype ι] (S : ι → Stream b) (hb : 1 < b)
    (hinj : Function.Injective (fun x => (weight S x, correction S x))) :
    AlgebraicIndependent ℚ (fun i => (S i).x) := by
  classical
  apply independent_of_list
  intro s p hs hp hperm
  obtain ⟨t, ht, hmax⟩ := s.exists_max_image List.length hs
  obtain ⟨l, hl, hr⟩ := select_rigid S hinj t
  have htlen : t.length = l.length := by rw [← hl, List.length_map]
  have hq : ∀ u ∈ s, u.length ≤ l.length := fun u hu => (hmax u hu).trans_eq htlen
  have hpm : p (l.map Prod.fst) ≠ 0 := by rw [hl]; exact hp t ht
  obtain ⟨C, hC, hupper⟩ := amplitude_upper S s p l.length
  obtain ⟨δ, hδ, hlower⟩ := amplitude_lower S hb l p hpm
  intro hz
  have hlim := cut_error S hb l s p
  rw [hz] at hlim
  have hnear : ∀ᶠ n : ℕ in atTop, |(b:ℝ)^(target S l n) *
      (∑ v ∈ s, (p v : ℝ) * (v.map (cut S (n^2))).prod)| < δ / 2 := by
    have h := hlim.abs.eventually_lt_const (show |(0:ℝ)| < δ / 2 by rw [abs_zero]; positivity)
    simpa only [zero_sub, mul_neg, abs_neg] using h
  suffices H : ∀ᶠ _n : ℕ in atTop, False by exact H.exists.choose_spec
  filter_upwards [hnear, hlower, word_den S hb l.length, gap_budget hb s l.length hq C δ hC hδ,
    isolated S hb l hr 6, realize_range S l, eventually_gt_atTop (0:ℕ)]
    with n hnearN hlo hden hbudget hiso hrr hn
  obtain ⟨D, hD, hDb, hclear⟩ := hden
  obtain ⟨hleft, hright⟩ := hbudget D hDb
  have hlen (v : List (ι × ℕ)) (hv : v ∈ terms (n^2) s) : v.length ≤ l.length := by
    simpa only [List.length_map] using hq _ (mem_terms.mp hv).1
  have hfirst : (realize S n l).map Prod.fst ∈ s := by rw [realize_fst, hl]; exact ht
  rw [expansion S] at hnearN
  apply (not_le.mpr hnearN)
  refine finite_gap hb hD (terms (n^2) s) (coeff S p) (cost S) (T := target S l n) (g := n^6)
    hC hlo ?_ ?_ ?_ ?_ ?_ hleft hright
  · intro v hv
    obtain ⟨z, hzv⟩ := hclear v (hlen v hv) (mem_terms.mp hv).2
    exact ⟨p (v.map Prod.fst) * z, by rw [coeff, mul_assoc, hzv, Int.cast_mul]⟩
  · exact fun v hv => hupper v (hlen _ hv) (mem_terms.mp hv).1
  · exact ⟨realize S n l, mem_terms.mpr ⟨hfirst, fun x hx => (hrr x hx).2⟩, rfl⟩
  · intro v hv he
    have hpos : 0 < n^6 := by positivity
    rcases hiso v (hlen v hv) with hvp | h | h
    · have heq := hperm _ (mem_terms.mp hv).1 _ hfirst (hvp.map Prod.fst)
      have hamp : amplitude S v = amplitude S (realize S n l) :=
        (hvp.map (fun x : ι × ℕ => (S x.1).u x.2)).prod_eq
      rw [coeff, coeff, heq, hamp]
    · omega
    · omega
  · intro v hv hne
    rcases hiso v (hlen v hv) with hvp | h
    · exact (hne (hvp.map (fun x : ι × ℕ => (S x.1).len x.2)).sum_eq).elim
    · exact h

theorem stream_independent (S : ι → Stream b) (hb : 1 < b)
    (hinj : Function.Injective (fun x => (weight S x, correction S x))) :
    AlgebraicIndependent ℚ (fun i => (S i).x) := by
  apply independent_of_subfamilies
  intro s
  apply stream_independent_finite (fun i : ↥s => S i.val) hb
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  have h' := hinj (a₁ := (i.val,k)) (a₂ := (j.val,l)) h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (Prod.mk.inj h').2

end PolySeam
end
