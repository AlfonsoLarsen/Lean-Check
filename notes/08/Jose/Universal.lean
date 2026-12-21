module
public import Jose.Extend

@[expose] public section

/-! A single word can protect every subword at once. This gives blocks
chosen before the selections, the polynomial coefficients or the competing words. -/

noncomputable section
open Filter Topology
namespace Jose
variable {ι : Type} {a : ι → ℕ → ℕ} {N : ℕ}

private theorem univ_wt_add (v z : Multiset (ι × ℕ)) :
    wt a (v + z) = wt a v + wt a z := by
  simp [wt]

/-- Complete a competing subword by the same complement. -/
theorem Protected.down {w : Multiset (ι × ℕ)} (hw : Protected a N w)
    {v : Multiset (ι × ℕ)} (hv : v ≤ w) : Protected a N v := by
  obtain ⟨z, rfl⟩ := exists_add_of_le hv
  intro u hu hne
  have hc : (u + z).card ≤ (v + z).card := by
    simpa only [Multiset.card_add] using Nat.add_le_add_right hu z.card
  have hh := hw (u + z) hc (fun e => hne (add_right_cancel e))
  rwa [univ_wt_add, univ_wt_add, Nat.dist_add_add_right] at hh

variable [Fintype ι]

private theorem full_word (a : ι → ℕ → ℕ) (hs : Sparse a) (hr : Rich a)
    (labels : Multiset ι) :
    ∃ K : ℕ, ∀ᶠ N : ℕ in atTop, ∃ w : Multiset (ι × ℕ),
      w.map Prod.fst = labels ∧ w.Nodup ∧ wt a w ≤ K * N ∧ Protected a N w := by
  classical
  induction labels using Multiset.induction_on with
  | empty =>
    refine ⟨0, Eventually.of_forall fun n => ⟨0, by simp, by simp, by simp [wt], ?_⟩⟩
    intro v hv hn
    exact (hn (Multiset.card_eq_zero.mp (by simpa using hv))).elim
  | cons i labels ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨C, hC, hstep⟩ := extend a hs hr K labels.card 1 i
    obtain ⟨n, hn⟩ := eventually_atTop.mp hK
    refine ⟨(K+1)*C, ?_⟩
    filter_upwards [eventually_ge_atTop n, hstep] with N hN hstepN
    obtain ⟨w, hw, hnd, hbound, hprot⟩ :=
      hn (C*N) (hN.trans (Nat.le_mul_of_pos_left N hC))
    have hcard : w.card = labels.card := by rw [← hw, Multiset.card_map]
    obtain ⟨s, hs1, hof⟩ := hstepN w hcard.le hbound hprot
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hs1
    obtain ⟨hak, hnew, hp⟩ := hof k hk
    refine ⟨(i,k) ::ₘ w, ?_, Multiset.nodup_cons.mpr ⟨hnew,hnd⟩, ?_, hp⟩
    · simp [hw]
    · have he : wt a ((i,k) ::ₘ w) = a i k + wt a w := by simp [wt]
      rw [he, Nat.mul_assoc, Nat.add_mul, one_mul]
      omega

/-- Prescribe all group labels at once, including repeated labels for
different choices in each slot. At every sufficiently large scale there is
one pool of pairwise distinct atoms. All its subwords are protected, so this
also holds for every choice of one atom per slot and every subset of slots. -/
theorem universal (a : ι → ℕ → ℕ) (hs : Sparse a) (hr : Rich a)
    (labels : Multiset ι) :
    ∃ K : ℕ, ∀ᶠ N : ℕ in atTop, ∃ w : Multiset (ι × ℕ),
      w.map Prod.fst = labels ∧ w.Nodup ∧
        ∀ v ≤ w, wt a v ≤ K * N ∧ Protected a N v := by
  obtain ⟨K, hK⟩ := full_word a hs hr labels
  refine ⟨K, ?_⟩
  filter_upwards [hK] with N hN
  obtain ⟨w, hw, hnd, hbound, hp⟩ := hN
  refine ⟨w, hw, hnd, fun v hv => ⟨?_, hp.down hv⟩⟩
  obtain ⟨z, he⟩ := exists_add_of_le hv
  rw [he, univ_wt_add] at hbound
  omega

end Jose
