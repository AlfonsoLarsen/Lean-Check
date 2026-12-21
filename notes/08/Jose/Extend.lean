module
public import Jose.Basic

@[expose] public section

/-! Uniform choice of the next atom, with protection against all words of at
most the target length. All scales below are natural numbers. -/

noncomputable section
open Filter Topology
namespace Jose

variable {ι : Type}

private theorem wt_cons' (a : ι → ℕ → ℕ) (w : Multiset (ι × ℕ)) (v : ι × ℕ) :
    wt a (v ::ₘ w) = a v.1 v.2 + wt a w := by
  simp [wt]

/-- Upper bound for the number of sums of at most d elements of a finite
collection, allowing repetitions. -/
private theorem finite_sums (a : ι → ℕ → ℕ) (s : Finset (ι × ℕ))
    (B : ℕ) (hB : s.card ≤ B) (d : ℕ) :
    ∃ t : Finset ℕ, t.card ≤ (B+1)^d ∧
      ∀ w : Multiset (ι × ℕ), w.card ≤ d → (∀ v ∈ w, v ∈ s) → wt a w ∈ t := by
  classical
  induction d with
  | zero =>
    refine ⟨{0}, by simp, ?_⟩
    intro w hw _
    have h : w = 0 := Multiset.card_eq_zero.mp (by omega)
    simp [h, wt]
  | succ d ih =>
    obtain ⟨t, ht, hw⟩ := ih
    let f : (ι × ℕ) × ℕ → ℕ := fun q => a q.1.1 q.1.2 + q.2
    refine ⟨{0} ∪ (s ×ˢ t).image f, ?_, ?_⟩
    · calc
        _ ≤ ({0} : Finset ℕ).card + ((s ×ˢ t).image f).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + B * (B+1)^d := by
            rw [Finset.card_singleton]
            exact Nat.add_le_add_left (Finset.card_image_le.trans
              ((Finset.card_product _ _).le.trans (Nat.mul_le_mul hB ht))) _
        _ ≤ _ := by
            rw [pow_succ', Nat.add_mul, one_mul]
            have := Nat.one_le_pow d (B+1) (by omega)
            omega
    · intro w
      induction w using Multiset.induction_on with
      | empty => simp [wt]
      | cons v w _ =>
        intro hc hm
        have hc' : w.card ≤ d := by rw [Multiset.card_cons] at hc; omega
        have hw' := hw w hc' (fun i hi => hm _ (Multiset.mem_cons_of_mem hi))
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(v, wt a w), Finset.mem_product.mpr
            ⟨hm v (Multiset.mem_cons_self _ _), hw'⟩, (wt_cons' _ _ _).symm⟩)

/-- An old word already protected at scale 4L only contains weights above L. -/
private theorem large_member (a : ι → ℕ → ℕ) {w : Multiset (ι × ℕ)} {L : ℕ}
    (h : Protected a (4*L) w) (hL : 0 < L) {v : ι × ℕ} (hv : v ∈ w) :
    L < a v.1 v.2 := by
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hv
  have hne : u ≠ v ::ₘ u := by
    intro he
    have := congrArg Multiset.card he
    rw [Multiset.card_cons] at this
    omega
  have hh := h u (by rw [Multiset.card_cons]; omega) hne
  rw [wt_cons'] at hh
  unfold Nat.dist at hh
  omega

/-- When a competitor has a small member, deletion leaves the old word.
The isolated new atom is then forced. -/
private theorem near_small (a : ι → ℕ → ℕ) {w v : Multiset (ι × ℕ)} {L N : ℕ}
    {q : ι × ℕ} (hN : N ≤ L) (hw : Protected a (4*L) w)
    (hq : a q.1 q.2 ≤ L)
    (hq' : ∀ u : ι × ℕ, u ≠ q → N ≤ Nat.dist (a q.1 q.2) (a u.1 u.2))
    (hv : v.card ≤ (q ::ₘ w).card)
    (hd : Nat.dist (wt a (q ::ₘ w)) (wt a v) < N)
    {b : ι × ℕ} (hb : b ∈ v) (hb' : a b.1 b.2 ≤ L) :
    v = q ::ₘ w := by
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hb
  simp only [Multiset.card_cons] at hv
  rw [wt_cons', wt_cons'] at hd
  unfold Nat.dist at hd
  have he : u = w := by
    by_contra hne
    have := hw u (by omega) hne
    unfold Nat.dist at this
    omega
  subst u
  have hbq : b = q := by
    by_contra hne
    have := hq' b hne
    unfold Nat.dist at this
    omega
  rw [hbq]

/-- Reject at most one candidate for each dangerous exponent. -/
private theorem avoid_sums (U t : Finset ℕ) (F : ℕ → ℕ) (N M : ℕ)
    (hc : M + t.card ≤ U.card)
    (hsep : ∀ k ∈ U, ∀ l ∈ U, k ≠ l → 3*N ≤ Nat.dist (F k) (F l)) :
    ∃ s : Finset ℕ, M ≤ s.card ∧ s ⊆ U ∧ ∀ k ∈ s, ∀ e ∈ t, N ≤ Nat.dist (F k) e := by
  classical
  let P := fun k => ∀ e ∈ t, N ≤ Nat.dist (F k) e
  let bad := U.filter (fun k => ¬ P k)
  have bad_spec : ∀ k ∈ bad, ∃ e ∈ t, Nat.dist (F k) e < N := by
    intro k hk
    have := (Finset.mem_filter.mp hk).2
    unfold P at this
    push Not at this
    exact this
  choose! g hg hg' using bad_spec
  have hcard : bad.card ≤ t.card := by
    apply Finset.card_le_card_of_injOn g
    · exact fun k hk => hg k hk
    · intro k hk l hl he
      by_contra hne
      have hdist := hsep k (Finset.mem_filter.mp hk).1 l (Finset.mem_filter.mp hl).1 hne
      have h1 := hg' k hk
      have h2 := hg' l hl
      rw [he] at h1
      unfold Nat.dist at hdist h1 h2
      omega
  refine ⟨U.filter P, ?_, Finset.filter_subset _ _, fun _ h => (Finset.mem_filter.mp h).2⟩
  have := Finset.card_filter_add_card_filter_not (s := U) P
  change (U.filter P).card + bad.card = U.card at this
  omega

/-- Uniform quantitative extension. The scale factor is chosen before N,
the old word, the selection of the new index, and every competitor. -/
theorem extend [Fintype ι] (a : ι → ℕ → ℕ) (hs : Sparse a) (hr : Rich a)
    (K d M : ℕ) (i : ι) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ w : Multiset (ι × ℕ),
      w.card ≤ d → wt a w ≤ K * (C * N) → Protected a (C*N) w →
      ∃ s : Finset ℕ, M ≤ s.card ∧ ∀ k ∈ s, a i k ≤ C*N ∧
        (i,k) ∉ w ∧ Protected a N ((i,k) ::ₘ w) := by
  classical
  obtain ⟨B, hB⟩ := hs (4*K+2)
  obtain ⟨A, hA⟩ := hr i (M + (B+1)^(d+1))
  let c := 3*A+1
  refine ⟨4*c, by unfold c; omega, ?_⟩
  obtain ⟨nB, hnB⟩ := eventually_atTop.1 hB
  obtain ⟨nA, hnA⟩ := eventually_atTop.1 hA
  refine eventually_atTop.2 ⟨nA+nB+1, ?_⟩
  intro N hN w hcard hw hprot
  let L := c*N
  have hNL : N ≤ L := Nat.le_mul_of_pos_left _ (by unfold c; omega)
  have hpos : 0 < L := by omega
  rw [Nat.mul_assoc] at hprot hw ⊢
  change Protected a (4*L) w at hprot
  change wt a w ≤ K*(4*L) at hw
  obtain ⟨W, hW, hW'⟩ := hnB L (by omega)
  obtain ⟨t, ht, ht'⟩ := finite_sums a W B hW (d+1)
  obtain ⟨U, hU, hU'⟩ := hnA (3*N) (by omega)
  have hsmall : ∀ k ∈ U, a i k ≤ L := by
    intro k hk
    have h := (hU' k hk).2.1
    exact h.trans (by unfold L c; nlinarith)
  let F := fun k => wt a ((i,k) ::ₘ w)
  have hsep : ∀ k ∈ U, ∀ l ∈ U, k ≠ l → 3*N ≤ Nat.dist (F k) (F l) := by
    intro k hk l _ hne
    have h := (hU' k hk).2.2 (i,l) (by simp [Ne.symm hne])
    change 3*N ≤ Nat.dist (a i k) (a i l) at h
    unfold F
    rw [wt_cons', wt_cons']
    simp only [Nat.dist, Nat.add_sub_add_right]
    exact h
  obtain ⟨s, hsM, hsU, hst⟩ := avoid_sums U t F N M (by omega) hsep
  refine ⟨s, hsM, ?_⟩
  intro k hk
  have hsk := hsmall k (hsU hk)
  refine ⟨by change a i k ≤ 4 * L; omega, ?_, ?_⟩
  · intro hmem
    exact (not_lt.mpr hsk) (large_member a hprot hpos hmem)
  · intro v hcv hne
    by_contra! hdist
    apply hne
    by_cases h : ∃ b ∈ v, a b.1 b.2 ≤ L
    · obtain ⟨b, hb, hb'⟩ := h
      exact near_small a hNL hprot hsk
        (fun z hz => le_trans (by omega : N ≤ 3*N) ((hU' k (hsU hk)).2.2 z hz)) hcv hdist hb hb'
    · exfalso
      have hw' : wt a w ≤ 4*K*L := by
        convert hw using 1
        ring
      have hc : v.card ≤ d+1 := by
        rw [Multiset.card_cons] at hcv
        omega
      have hvt : wt a v ∈ t := by
        apply ht' v hc
        intro b hb
        apply hW'
        · have hbl : ¬a b.1 b.2 ≤ L := fun hbl => h ⟨b,hb,hbl⟩
          omega
        · have hbv : a b.1 b.2 ≤ wt a v := by
            obtain ⟨u, he⟩ := Multiset.exists_cons_of_mem hb
            rw [he, wt_cons']
            omega
          rw [wt_cons'] at hdist
          change Nat.dist (a i k + wt a w) (wt a v) < N at hdist
          unfold Nat.dist at hdist
          rw [Nat.add_mul]
          omega
      exact (not_lt.mpr (hst k hk (wt a v) hvt)) hdist

end Jose
