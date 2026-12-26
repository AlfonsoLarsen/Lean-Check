module

public import PolySeam.Cluster
public import PolySeam.Expansion
public import PolySeam.Scale

@[expose] public section

/-! # Integer margins for an isolated group of words

The target word has maximal length in the support. We retain all labels
in its leading group whose variable words occur in the support. After
taking the floor of one tenth of the relative isolation radius, an interval
of two margins contains the entire group. The surrounding gap is uniform
over all competing words in the expansion.
-/

namespace PolySeam
open Filter Topology

variable {ι : Type} {b : ℕ} (S : ι → Stream b)

/-- With positive realized widths no offset has been lost by truncation. -/
private theorem decode_realize (n : ℕ) (u : List (ι × ℤ))
    (hu : ∀ x ∈ realize S n u, 0 < x.2) :
    (realize S n u).map (fun x => (x.1, (x.2 : ℤ) - (S x.1).d * (n : ℤ))) = u := by
  unfold realize at *
  rw [List.map_map]
  refine (List.map_congr_left ?_).trans (List.map_id u)
  rintro ⟨i,k⟩ hk
  have h := hu _ (List.mem_map_of_mem hk)
  change 0 < widthAt (S i).d k n at h
  change (i, (widthAt (S i).d k n : ℤ) - (S i).d * (n : ℤ)) = (i,k)
  unfold widthAt at *
  exact Prod.ext rfl (by dsimp; omega)

/-- Equal leading weights differ by less than the window radius eventually. -/
private theorem close_targets (hb : 1 < b) (l u : List (ι × ℤ))
    (hwu : (u.map (weight S)).sum = (l.map (weight S)).sum) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, target S l n - margin b δ n ≤ target S u n ∧
      target S u n ≤ target S l n - margin b δ n + 2 * margin b δ n := by
  have ht := ((target_first S hb u).sub (target_first S hb l)).abs
  rw [hwu, sub_self, abs_zero] at ht
  filter_upwards [ht.eventually_lt_const hδ, eventually_gt_atTop (0 : ℕ)] with n h hn
  have hs : 0 < radixScale b n := by unfold radixScale; positivity
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_iff₀ hs] at h
  have hlt : δ * radixScale b n < (margin b δ n : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨h₁, h₂⟩ := abs_sub_lt_iff.mp (h.trans hlt)
  have hl : target S l n < target S u n + margin b δ n + 1 := by
    exact_mod_cast (show (target S l n : ℝ) < target S u n + (margin b δ n : ℝ) + 1 by
      linarith)
  have hu : target S u n < target S l n + margin b δ n + 1 := by
    exact_mod_cast (show (target S u n : ℝ) < target S l n + (margin b δ n : ℝ) + 1 by
      linarith)
  omega

private theorem far_target {a d g : ℕ}
    (h : 10 * (g : ℝ) ≤ |(a : ℝ) - (d : ℝ)|) :
    a + 8 * g ≤ d - g ∨ d - g + 10 * g ≤ a := by
  rcases le_abs.mp h with hpos | hneg
  · have : d + 10 * g ≤ a := by
      exact_mod_cast (show (d : ℝ) + 10 * g ≤ a by linarith)
    omega
  · have : a + 10 * g ≤ d := by
      exact_mod_cast (show (a : ℝ) + 10 * g ≤ d by linarith)
    omega

private theorem target_range (hb : 1 < b) (l : List (ι × ℤ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, target S l n - margin b δ n + 10 * margin b δ n ≤
      M * (n * b^n) := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((l.map (weight S)).sum + 1 + 10 * δ)
  refine ⟨M, ?_⟩
  filter_upwards [(target_first S hb l).eventually_lt_const (lt_add_one _),
    eventually_gt_atTop (0 : ℕ)] with n h hn
  have hs : 0 < radixScale b n := by unfold radixScale; positivity
  have hlow : (margin b δ n : ℝ) ≤ δ * radixScale b n := Nat.floor_le (mul_pos hδ hs).le
  have htop : (target S l n : ℝ) + 10 * margin b δ n ≤ (M : ℝ) * radixScale b n := by
    linarith only [(div_lt_iff₀ hs).mp h, hlow, mul_le_mul_of_nonneg_right hM hs.le]
  have hnat : target S l n + 10 * margin b δ n ≤ M * (n * b^n) := by
    unfold radixScale at htop
    exact_mod_cast htop
  omega

/-- Uniform integer margins for the part of the leading cluster present in
a fixed finite support. The constants do not depend on coefficient heights. -/
theorem relative_cluster {ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}
    (S : ι → Stream b) (hb : 1 < b)
    (hinj : Function.Injective (fun x => (weight S x, correction S x)))
    (s : Finset (List ι)) (hs : s.Nonempty) :
    ∃ (F : Finset (List (ι × ℤ))) (δ : ℝ) (M q : ℕ) (T : ℕ → ℕ),
      0 < δ ∧ F.Nonempty ∧ (∀ t ∈ s, t.length ≤ q) ∧
      (∀ u ∈ F, u.map Prod.fst ∈ s ∧ u.length = q ∧ Rigid (weight S) (correction S) u) ∧
      (∀ u ∈ F, ∀ v ∈ F, (u.map (weight S)).sum = (v.map (weight S)).sum) ∧
      ∀ᶠ n : ℕ in atTop,
        let g := margin b δ n
        let m := F.image (realize S n)
        T n + 10*g ≤ M*(n*b^n) ∧ Set.InjOn (realize S n) ↑F ∧ m ⊆ terms (n^2) s ∧
        (∀ i ∈ m, T n ≤ cost S i ∧ cost S i ≤ T n + 2*g) ∧
        (∀ i ∈ terms (n^2) s, i ∉ m → cost S i + 8*g ≤ T n ∨ T n + 10*g ≤ cost S i) := by
  obtain ⟨t, ht, hq⟩ := s.exists_max_image List.length hs
  obtain ⟨l, G, ρ, hρ, hl, hGl, hG, hwin⟩ := select_cluster S hb hinj t
  let F := G.filter fun u => u.map Prod.fst ∈ s
  let δ := ρ / 10
  have hδ : 0 < δ := by unfold δ; positivity
  let T := fun n => target S l n - margin b δ n
  obtain ⟨M, hM⟩ := target_range S hb l hδ
  have hF (u) (hu : u ∈ F) : u ∈ G ∧ u.map Prod.fst ∈ s := Finset.mem_filter.mp hu
  have hwu (u) (hu : u ∈ F) : (u.map (weight S)).sum = (l.map (weight S)).sum :=
    (hG u (hF u hu).1).1
  have hrange : ∀ᶠ n : ℕ in atTop, ∀ u ∈ F,
      ∀ x ∈ realize S n u, 0 < x.2 ∧ x.2 ≤ n^2 :=
    (eventually_all_finset F).mpr fun u _ => realize_range S u
  have hclose : ∀ᶠ n : ℕ in atTop, ∀ u ∈ F,
      T n ≤ target S u n ∧ target S u n ≤ T n + 2 * margin b δ n :=
    (eventually_all_finset F).mpr fun u hu => close_targets S hb l u (hwu u hu) hδ
  refine ⟨F, δ, M, t.length, T, hδ, ⟨l, Finset.mem_filter.mpr ⟨hGl, hl.symm ▸ ht⟩⟩,
    hq, ?_, ?_, ?_⟩
  · exact fun u hu => ⟨(hF u hu).2, (hG u (hF u hu).1).2⟩
  · exact fun u hu v hv => (hwu u hu).trans (hwu v hv).symm
  filter_upwards [hM, hrange, hclose, hwin] with n hbound hr hn hw
  refine ⟨hbound, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv he
    have h₁ := decode_realize S n u (fun x hx => (hr u hu x hx).1)
    have h₂ := decode_realize S n v (fun x hx => (hr v hv x hx).1)
    rw [he] at h₁
    exact h₁.symm.trans h₂
  · intro i hi
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
    exact mem_terms.mpr ⟨by rw [realize_fst]; exact (hF u hu).2,
      fun x hx => (hr u hu x hx).2⟩
  · intro i hi
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
    exact hn u hu
  · intro i hi hnot
    have hmem := (mem_terms.mp hi).1
    have hlen : i.length ≤ t.length := by simpa using hq _ hmem
    have hfar : ρ * radixScale b n ≤ |(cost S i : ℝ) - target S l n| := by
      by_contra! h
      obtain ⟨u, hu, rfl⟩ := hw i hlen h
      rw [realize_fst] at hmem
      exact hnot (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hmem⟩, rfl⟩)
    have hfloor : (margin b δ n : ℝ) ≤ δ * radixScale b n :=
      Nat.floor_le (by unfold radixScale; positivity)
    have hscale : 10 * (margin b δ n : ℝ) ≤ ρ * radixScale b n := by
      unfold δ at hfloor
      linarith only [hfloor]
    exact far_target (hscale.trans hfar)

end PolySeam
