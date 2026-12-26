module
public import PolySeam.Model

@[expose] public section

/-! # Moving slots of a monotone calendar

Along any ultrafilter, a bounded normalized position either vanishes at the
first scale or is eventually read at a single, fixed integer displacement.
-/

namespace PolySeam
open Filter Topology

/-- The second-order limit implies the first-order one by division by `n`. -/
theorem Growth.first {b : ℕ} (G : Growth b) (hb : 1 < b) (k : ℤ) :
    Tendsto (fun n => (G.len (widthAt G.d k n) : ℝ) / radixScale b n) atTop (𝓝 (G.w k)) := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.zero_lt_one.trans hb)
  have hlim := (G.asymp k).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsum := hlim.add (tendsto_const_nhds (x := G.w k))
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  unfold radixScale
  field_simp
  ring

/-- A bounded integer-valued observable of an ultrafilter is constant on a
member of that ultrafilter. -/
private theorem slot_fixed {ι : Type*} (U : Ultrafilter ι) (t : ι → ℤ) (l u : ℤ)
    (hl : ∀ᶠ i in U, l ≤ t i) (hu : ∀ᶠ i in U, t i ≤ u) :
    ∃ k : ℤ, ∀ᶠ i in U, t i = k := by
  by_contra h
  have hall : ∀ᶠ i in U, ∀ k ∈ Finset.Icc l u, t i ≠ k := by
    refine (eventually_all_finset _).mpr fun k _ => Ultrafilter.eventually_not.mpr ?_
    exact fun hk => h ⟨k, hk⟩
  obtain ⟨i, hi, hl', hu'⟩ := (hall.and (hl.and hu)).exists
  exact hi (t i) (Finset.mem_Icc.mpr ⟨hl', hu'⟩) rfl

/-- Dichotomy for an arbitrary moving width. We only need nonnegativity of
the lengths and the two limits of the first coefficient at infinity. -/
theorem Growth.classify {b : ℕ} (G : Growth b) (hb : 1 < b)
    (U : Ultrafilter ℕ) (N h : ℕ → ℕ) (hN : Tendsto N U atTop) (K : ℝ)
    (hbd : ∀ᶠ n in U, (G.len (h n) : ℝ) / radixScale b (N n) ≤ K) :
    Tendsto (fun n => (G.len (h n) : ℝ) / radixScale b (N n)) U (𝓝 0) ∨
      ∃ k : ℤ, ∀ᶠ n in U, h n = widthAt G.d k (N n) := by
  let t : ℕ → ℤ := fun n => (h n : ℤ) - (G.d : ℤ) * N n
  have hscale (n : ℕ) : 0 ≤ radixScale b n := by unfold radixScale; positivity
  have hcompare (n i j : ℕ) (hij : i ≤ j) :
      (G.len i : ℝ) / radixScale b n ≤ (G.len j : ℝ) / radixScale b n :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (G.mono hij)) (hscale n)
  obtain ⟨u, hu⟩ := (G.large.eventually (eventually_gt_atTop K)).exists
  have hupper : ∀ᶠ n in U, t n ≤ u := by
    filter_upwards [hbd, ((G.first hb u).comp hN).eventually_const_lt hu] with n hn hgt
    have hlt : h n < widthAt G.d u (N n) := by
      exact lt_of_not_ge fun hge => hgt.not_ge ((hcompare (N n) _ _ hge).trans hn)
    unfold t
    unfold widthAt at hlt
    omega
  by_cases hlow : ∃ l : ℤ, ∀ᶠ n in U, l ≤ t n
  · obtain ⟨l, hl⟩ := hlow
    obtain ⟨k, hk⟩ := slot_fixed U t l u hl hupper
    right
    refine ⟨k, ?_⟩
    filter_upwards [hk] with n hn
    unfold t at hn
    unfold widthAt
    omega
  · left
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun ε hε => ?_⟩
    · exact Eventually.of_forall fun n =>
        ha.trans_le (div_nonneg (Nat.cast_nonneg _) (hscale _))
    obtain ⟨k, hk⟩ := (G.small.eventually_lt_const hε).exists
    have hlt : ∀ᶠ n in U, ¬k ≤ t n :=
      Ultrafilter.eventually_not.mpr fun he => hlow ⟨k, he⟩
    filter_upwards [hlt, ((G.first hb k).comp hN).eventually_lt_const hk] with n hn he
    have hle : h n ≤ widthAt G.d k (N n) := by
      unfold t at hn
      unfold widthAt
      omega
    exact (hcompare (N n) _ _ hle).trans_lt he

end PolySeam

#print axioms PolySeam.Growth.first
#print axioms PolySeam.Growth.classify
