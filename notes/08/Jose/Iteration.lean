module
public import Jose.Extend

@[expose] public section

/-! Successive isolated choices with uniform bounds for every admissible
selection rule. The rule can depend on the scale, as can the chosen colours. -/
noncomputable section
open Filter Topology
namespace Jose

private theorem eventually_mul_nat {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n)
    {r : ℕ} (hr : 0 < r) : ∀ᶠ n : ℕ in atTop, P (r * n) := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  exact eventually_atTop.mpr ⟨n, fun m hm => hn _ (hm.trans (Nat.le_mul_of_pos_left m hr))⟩

/-- Select a protected word for any induction property Q. The size bound and
the threshold are uniform in Q. -/
theorem iterate_marks {ι : Type} [Fintype ι] (a : ι → ℕ → ℕ) (hs : Sparse a)
    (hr : Rich a) (M D : ℕ) :
    ∃ K : ℕ, ∀ᶠ N : ℕ in atTop,
      ∀ Q : ℕ → Multiset (ι × ℕ) → Prop, Q 0 0 →
        (∀ d < D, ∀ w, Q d w → ∃ i : ι, ∀ s : Finset ℕ, M ≤ s.card →
          ∃ k ∈ s, Q (d+1) ((i,k) ::ₘ w)) →
        ∃ w : Multiset (ι × ℕ), w.card = D ∧ wt a w ≤ K * N ∧ Protected a N w ∧ Q D w := by
  classical
  induction D with
  | zero =>
    refine ⟨0, Eventually.of_forall ?_⟩
    intro N Q h0 _
    refine ⟨0, rfl, by simp [wt], ?_, h0⟩
    intro v hv hn
    exact (hn (Multiset.card_eq_zero.mp (by simpa using hv))).elim
  | succ d ih =>
    obtain ⟨K, hK⟩ := ih
    choose C hC hstep using extend a hs hr K d M
    let R := ∏ i, C i
    have hR : 0 < R := Finset.prod_pos (fun i _ => hC i)
    have he (i : ι) : C i * (R / C i) = R :=
      Nat.mul_div_cancel' (Finset.dvd_prod_of_mem C (Finset.mem_univ i))
    have hp (i : ι) : 0 < R / C i :=
      (Nat.mul_pos_iff_of_pos_left (hC i)).mp (by rw [he]; exact hR)
    refine ⟨(K+1)*R, ?_⟩
    filter_upwards [eventually_mul_nat hK hR,
      eventually_all.2 (fun i => eventually_mul_nat (hstep i) (hp i))] with N hKN hN
    intro Q h0 hQ
    obtain ⟨w, hw, hwK, hwP, hwQ⟩ := hKN Q h0
      (fun j hj => hQ j (Nat.lt_succ_of_lt hj))
    obtain ⟨i, hi⟩ := hQ d (Nat.lt_succ_self _) w hwQ
    have step := hN i
    rw [← Nat.mul_assoc (C i), he] at step
    obtain ⟨s, hsM, hks⟩ := step w hw.le hwK hwP
    obtain ⟨k, hk, hkQ⟩ := hi s hsM
    obtain ⟨hkw, _, hkP⟩ := hks k hk
    refine ⟨(i,k) ::ₘ w, by rw [Multiset.card_cons, hw], ?_, ?_, hkQ⟩
    · simp only [wt, Multiset.map_cons, Multiset.sum_cons] at hwK ⊢
      rw [Nat.mul_assoc, Nat.add_mul, one_mul]
      omega
    · intro v hv hne
      exact (Nat.le_mul_of_pos_left N (hp i)).trans (hkP v hv hne)

end Jose
