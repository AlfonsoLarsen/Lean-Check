module
public import Star.ProfileData

/-! Growth estimates for rational profiles, including phases whose
single-step ratio tends to one but whose exponent gap still diverges. -/
@[expose] public section
open Filter Topology
namespace Star
variable {u : ℕ → ℕ}

/-- A multiplicative gain over bounded blocks suffices to control prefix cost. -/
theorem mass_of_blocks (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    {p : ℕ} (hpos : 0 < p) {r : ℝ} (hr : 1 < r)
    (hl : ∀ᶠ k in atTop, r * u k ≤ (u (k+p) : ℝ)) :
    ∃ M : ℕ, ∀ k, ∑ i ∈ Finset.range k, u i ≤ M*u k := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp hl
  obtain ⟨c,hc⟩ := exists_nat_gt ((p:ℝ)/(r-1))
  let d := c + ∑ i ∈ Finset.range (n+p), u i
  have hd : (p:ℝ) ≤ (d:ℝ)*(r-1) := by
    apply (div_le_iff₀ (sub_pos.mpr hr)).mp
    exact hc.le.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have step (k : ℕ) (hk : n ≤ k) : (d+p)*u k ≤ d*u (k+p) := by
    have l := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) (u k))
    have g := mul_le_mul_of_nonneg_left (hn k hk) (Nat.cast_nonneg (α := ℝ) d)
    have e : ((d:ℝ)+p)*u k ≤ d*(u (k+p):ℝ) := by linarith only [l,g]
    exact_mod_cast e
  refine ⟨d+p, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k ≤ n+p
    · have hle := Finset.sum_le_sum_of_subset (f := u) (Finset.range_mono hk)
      exact hle.trans (((Nat.le_add_left _ c).trans (Nat.le_add_right d p)).trans
        (Nat.le_mul_of_pos_right _ (hp k)))
    obtain ⟨j,rfl⟩ : ∃ j, k = j+p := ⟨k-p,by omega⟩
    have hlast : ∑ i ∈ Finset.range p, u (j+i) ≤ p*u (j+p) := by
      simpa only [Finset.card_range, smul_eq_mul] using Finset.sum_le_card_nsmul
        (Finset.range p) (fun i => u (j+i)) (u (j+p))
          (fun i hi => (hu (Nat.add_lt_add_left (Finset.mem_range.mp hi) j)).le)
    rw [Finset.sum_range_add, add_mul]
    exact Nat.add_le_add ((ih j (by omega)).trans (step j (by omega))) hlast

/-- Finitely many phase estimates combine into a single eventual estimate. -/
theorem eventually_of_phases {p : ℕ} (hpos : 0 < p)
    {P : ℕ → Prop} (h : ∀ i < p, ∀ᶠ k in atTop, P (p*k+i)) :
    ∀ᶠ k in atTop, P k := by
  have hf : ∀ᶠ k in atTop, ∀ i ∈ Finset.range p, P (p*k+i) :=
    (Finset.range p).eventually_all.mpr fun i hi => h i (Finset.mem_range.mp hi)
  obtain ⟨k,hk⟩ := eventually_atTop.mp hf
  filter_upwards [eventually_ge_atTop (k*p)] with n hn
  simpa only [Nat.div_add_mod] using hk (n/p) ((Nat.le_div_iff_mul_le hpos).mpr hn)
    (n%p) (Finset.mem_range.mpr (Nat.mod_lt n hpos))

theorem uniform_of_phases (hp : ∀ i, 0 < u i)
    {p d : ℕ} (hpos : 0 < p) (r : ℕ → ℝ) (hr : ∀ i < p, 1 < r i)
    (hl : ∀ i < p, Tendsto (fun k => (u (p*k+i+d):ℝ) / u (p*k+i)) atTop (𝓝 (r i))) :
    ∃ s : ℝ, 1 < s ∧ ∀ᶠ k in atTop, s * u k ≤ (u (k+d) : ℝ) := by
  obtain ⟨j,hj,hj'⟩ := (Finset.range p).exists_min_image r ⟨0, Finset.mem_range.mpr hpos⟩
  obtain ⟨s,hs,hs'⟩ := exists_between (hr j (Finset.mem_range.mp hj))
  refine ⟨s,hs,eventually_of_phases hpos (fun i hi => ?_)⟩
  have hsi := hs'.trans_le (hj' i (Finset.mem_range.mpr hi))
  filter_upwards [(hl i hi).eventually (lt_mem_nhds hsi)] with k hk
  exact ((lt_div_iff₀ (Nat.cast_pos.mpr (hp _))).mp hk).le

theorem growth_of_phases (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    {p : ℕ} (hpos : 0 < p) (r : ℕ → ℝ) (hr : ∀ i < p, 1 < r i)
    (hl : ∀ i < p, Tendsto (fun k => (u (p*k+i+1):ℝ) / u (p*k+i)) atTop (𝓝 (r i))) :
    (∃ M : ℕ, ∀ k, ∑ i ∈ Finset.range k, u i ≤ M*u k) ∧
      Tendsto (fun k => u (k+1)-u k) atTop atTop := by
  obtain ⟨s,hs,hl'⟩ := uniform_of_phases hp hpos r hr hl
  refine ⟨mass_of_blocks hu hp Nat.one_pos hs hl', ?_⟩
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  have ht : Tendsto (fun k => (u k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop
  refine tendsto_atTop_mono' atTop ?_ (ht.const_mul_atTop (sub_pos.mpr hs))
  filter_upwards [hl'] with k hk
  rw [Nat.cast_sub (hu (Nat.lt_succ_self k)).le, sub_mul, one_mul]
  exact sub_le_sub hk le_rfl

end Star
