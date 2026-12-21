module

public import Seam.Collision
public import Seam.Data

/-! Nonvanishing Taylor classes for fixed coefficients and a moving series
with a fixed linear term. -/

@[expose] public section

open Filter Topology
namespace Seam

/-- A single nonzero Taylor coefficient suffices for fixed series. Other
members of its class may collide, but cannot cancel it eventually. -/
theorem fixed_witness {E : Subfield ℂ} {a b : ℕ} (hab : b < a) (hb : 2 ≤ b)
    (hc : a.Coprime b) {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    {α : E} (ha0 : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (c : ℕ → E)
    (hz : c 0 = 0) (hne : ∃ i, c i ≠ 0) :
    Witness a b α u (fun _ => c) := by
  classical
  obtain ⟨v,hv⟩ := hne
  have hv' : 0 < v := Nat.pos_of_ne_zero (fun h => hv (h.symm ▸ hz))
  intro D hD
  obtain ⟨L,J,j,d,hL,hj,hd,hg,hnd,hA,hB⟩ := choose_window hab hb hc hD hv'
  let W := v*(a^j*b^(J-j))
  let T := (box J d).filter (fun p => wt a b J p = W)
  let I := T.filter (fun p => c p.2 ≠ 0)
  have hW : 0 < W :=
    Nat.mul_pos hv' (Nat.mul_pos (pow_pos (show 0 < a by omega) _)
      (pow_pos (show 0 < b by omega) _))
  have ht : (j,v) ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hd⟩,rfl⟩
  have hi : I.Nonempty := ⟨(j,v),Finset.mem_filter.mpr ⟨ht,hv⟩⟩
  have hI (p) (h : p ∈ I) : p.1 ≤ J ∧
      p.2 * (a^p.1 * b^(J-p.1)) = W ∧ c p.2 ≠ 0 := by
    obtain ⟨ht',hn⟩ := Finset.mem_filter.mp h
    obtain ⟨hp',he⟩ := Finset.mem_filter.mp ht'
    exact ⟨(Finset.mem_range.mp (Finset.mem_product.mp hp').1).le,he,hn⟩
  refine ⟨L,J,d,W,hL,hg,hnd,hA,hB,?_⟩
  apply (frequent_class hab hb hc hu hp hlim ha0 ha1 c I hi J W hW hI).mono
  intro k hk
  apply ne_of_eq_of_ne _ hk
  symm
  apply Finset.sum_subset (Finset.filter_subset _ T)
  intro p hT hp'
  have h0 : c p.2 = 0 := by
    by_contra h
    exact hp' (Finset.mem_filter.mpr ⟨hT,h⟩)
  simp [h0]

/-- A selected singleton class stays nonzero even for moving coefficients
when the linear coefficient is one. -/
theorem sign_witness {E : Subfield ℂ} {a b : ℕ} (hab : b < a) (hb : 2 ≤ b)
    (hc : a.Coprime b) {u : ℕ → ℕ} (_hu : StrictMono u) (_hp : ∀ k, 0 < u k)
    (_hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    {α : E} (ha0 : α ≠ 0) (_ha1 : ‖(α:ℂ)‖ < 1) (c : ℕ → ℕ → E)
    (hone : ∀ k, c k 1 = 1) : Witness a b α u c := by
  intro D hD
  obtain ⟨L,J,j,d,hL,hj,hd,hg,hnd,hA,hB,huniq⟩ := choose_sign_window hab hb hc hD
  let W := 1*(a^j*b^(J-j))
  let T := (box J d).filter (fun p => wt a b J p = W)
  have ht : (j,1) ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hd⟩,rfl⟩
  refine ⟨L,J,d,W,hL,hg,hnd,hA,hB,?_⟩
  apply Filter.Eventually.frequently
  apply Filter.Eventually.of_forall
  intro k
  rw [Finset.sum_eq_single_of_mem _ ht]
  · simp [summand, hone, ha0]
  · intro p h hp'
    obtain ⟨hp'',he⟩ := Finset.mem_filter.mp h
    exact (hp' (huniq p (Finset.mem_range.mp (Finset.mem_product.mp hp'').1) he)).elim

end Seam
