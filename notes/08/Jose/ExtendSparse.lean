module
public import Jose.Basic
public import Jose.RichLimit

@[expose] public section

/-! Bounded population of each multiplicative window. -/

noncomputable section
open Filter Topology
namespace Jose

private theorem population {a : ℕ → ℕ} {r : ℝ}
    (hm : StrictMono a) (hr : 1 < r)
    (ht : Tendsto (fun k => (a (k+1) : ℝ) / a k) atTop (𝓝 r)) (K : ℕ) :
    ∃ d : ℕ, ∀ᶠ N : ℕ in atTop, ∃ k : ℕ,
      ∀ j : ℕ, N ≤ a j → a j ≤ K * N → k ≤ j ∧ j < k + d := by
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (K : ℝ) hr
  obtain ⟨t, h⟩ := eventually_atTop.1
    ((shiftRatio hm ht d).eventually (lt_mem_nhds hd))
  refine ⟨d, eventually_atTop.2 ⟨a t + 1, ?_⟩⟩
  intro N hN
  have hex : ∃ k : ℕ, N ≤ a k := ⟨N, hm.id_le N⟩
  let k := Nat.find hex
  have hNk : N ≤ a k := Nat.find_spec hex
  have htk : t ≤ k := by
    by_contra! hkt
    have := hm hkt
    omega
  have h' : (K : ℝ) < a (k+d) / (a k : ℝ) := h k htk
  have h'' : K * a k < a (k+d) := by
    have hp : (0 : ℝ) < a k := Nat.cast_pos.mpr (by omega)
    exact_mod_cast (lt_div_iff₀ hp).mp h'
  refine ⟨k, ?_⟩
  intro j hj hj'
  exact ⟨Nat.find_min' hex hj, hm.lt_iff_lt.mp
    ((hj'.trans (Nat.mul_le_mul_left _ hNk)).trans_lt h'')⟩

theorem sparse_of_ratios {ι : Type} [Fintype ι] (a : ι → ℕ → ℕ) (r : ι → ℝ)
    (hm : ∀ i, StrictMono (a i)) (hr : ∀ i, 1 < r i)
    (ht : ∀ i, Tendsto (fun k => (a i (k+1) : ℝ) / a i k) atTop (𝓝 (r i))) :
    Sparse a := by
  classical
  intro K
  choose d hd using fun i => population (hm i) (hr i) (ht i) K
  refine ⟨∑ i, d i, ?_⟩
  filter_upwards [eventually_all.2 hd] with N hN
  choose k hk using hN
  let s := fun i => (Finset.range (d i)).image (fun t => (i, k i + t))
  refine ⟨Finset.univ.biUnion s, Finset.card_biUnion_le.trans ?_, ?_⟩
  · apply Finset.sum_le_sum
    intro i _
    exact Finset.card_image_le.trans (Finset.card_range _).le
  · rintro ⟨i, j⟩ hj hj'
    obtain ⟨hl, hu⟩ := hk i j hj hj'
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr
      ⟨j - k i, Finset.mem_range.mpr (by omega), by simp [Nat.add_sub_of_le hl]⟩

end Jose
