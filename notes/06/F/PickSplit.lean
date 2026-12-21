module

public import F.Pick

/-! A splitting assertion for one additional large power suffices to isolate
each prescribed monomial.  The induction first minimizes the number of
summands needed, then uses the sum of their bases to force the final label. -/

@[expose] public section
namespace Fred

theorem pick_of_split {ι : Type} [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 2 ≤ d i)
    (hi : Function.Injective d)
    (h : ∀ (b : ℕ), 2 ≤ b → ∀ D T E : ℕ, ∃ n : ℕ, ∀ Q : Multiset (ι × ℕ),
      Q.card ≤ D → ∀ e ≤ E, e + cost d Q = T + b^n →
        ∃ A B : Multiset (ι × ℕ), Q = A+B ∧ e + cost d A = T ∧
          B ≠ 0 ∧ (∀ p : ι × ℕ, B = {p} → d p.1 ≤ b)) : Pick d := by
  intro I E t ht
  induction I using Multiset.induction_on with
  | empty =>
    refine ⟨0,rfl,?_⟩
    intro Q e _ hc he
    have hQ : Q = 0 := Multiset.card_eq_zero.mp (by simp only [Multiset.card_zero] at hc; omega)
    subst Q
    exact ⟨Nat.add_right_cancel he, rfl⟩
  | @cons i I ih =>
    obtain ⟨M,hM,hm⟩ := ih
    obtain ⟨n,hs⟩ := h (d i) (hd i) (I.card+1) (t + cost d M) E
    refine ⟨(i,n) ::ₘ M, by simp [hM],?_⟩
    intro Q e he hc heq
    rw [Multiset.card_cons] at hc
    have hstep : e + cost d Q = t + cost d M + d i ^ n := by
      rw [heq]
      simp only [cost, Multiset.map_cons, Multiset.sum_cons]
      ac_rfl
    obtain ⟨A,B,rfl,hA,hB,hb⟩ := hs Q (by omega) e he hstep
    rw [Multiset.card_add] at hc
    have hbpos := Multiset.card_pos.mpr hB
    have ha : I.card ≤ A.card := by
      by_contra! hlt
      obtain ⟨_,rfl⟩ := hm A e he (Or.inl hlt) hA
      have hcount := congrArg Multiset.card hM
      rw [Multiset.card_map] at hcount
      omega
    obtain ⟨⟨j,k⟩,rfl⟩ := Multiset.card_eq_one.mp (show B.card = 1 by omega)
    have hj : d j ≤ d i := hb (j,k) rfl
    have hwt : weight d (i ::ₘ I) ≤ weight d ((A + {(j,k)}).map Prod.fst) :=
      (hc.resolve_left (by omega)).2
    simp only [weight, Multiset.map_cons, Multiset.sum_cons, Multiset.map_add,
      Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton] at hwt
    have hsmall : weight d I ≤ weight d (A.map Prod.fst) := by
      unfold weight
      omega
    obtain ⟨rfl,rfl⟩ := hm A e he (Or.inr ⟨by omega,hsmall⟩) hA
    rw [hM] at hwt
    have heq' : d j = d i := by omega
    obtain rfl := hi heq'
    simp only [cost, Multiset.map_add, Multiset.map_singleton, Multiset.sum_add,
      Multiset.sum_singleton, add_assoc] at hstep
    have hk : k = n := Nat.pow_right_injective (hd j) (by change d j ^ k = d j ^ n; omega)
    subst k
    exact ⟨rfl, by rw [add_comm,Multiset.singleton_add]⟩

#print axioms pick_of_split

end Fred
