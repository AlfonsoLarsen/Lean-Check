module
public import F.Pick
public import F.Phase

/-! Splitting a sum with one new, very large power.

Along a suitable ultrafilter a bounded list of competitors splits into
terms of negligible size and terms at fixed integer offsets from their
reference powers.  The phase condition turns the limiting equality of
the leading part into an exact equality of integers. -/

@[expose] public section
open Filter Topology
namespace Fred
noncomputable section

variable {ι : Type} [Fintype ι]

private theorem big_zpow {d : ℝ} (hd : 1 < d) :
    Tendsto (fun j : ℤ => d ^ j) atTop atTop := by
  refine tendsto_atTop.mpr fun y => ?_
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt y hd
  filter_upwards [eventually_ge_atTop (n : ℤ)] with j hj
  exact hn.le.trans (by simpa only [zpow_natCast] using zpow_le_zpow_right₀ hd.le hj)

private theorem offset_trichotomy (U : Ultrafilter ℕ) (z : ℕ → ℤ) :
    Tendsto z (U : Filter ℕ) atBot ∨ Tendsto z (U : Filter ℕ) atTop ∨
      ∃ j : ℤ, ∀ᶠ k in (U : Filter ℕ), z k = j := by
  by_cases hlo : Tendsto z (U : Filter ℕ) atBot
  · exact .inl hlo
  by_cases hhi : Tendsto z (U : Filter ℕ) atTop
  · exact .inr (.inl hhi)
  rw [tendsto_atBot] at hlo
  rw [tendsto_atTop] at hhi
  obtain ⟨a,ha⟩ := not_forall.mp hlo
  obtain ⟨b,hb⟩ := not_forall.mp hhi
  have h : ∀ᶠ k in (U : Filter ℕ), ∃ j ∈ Set.Icc a b, z k = j := by
    filter_upwards [Ultrafilter.eventually_not.mpr ha, Ultrafilter.eventually_not.mpr hb]
      with k hk hk'
    exact ⟨z k, ⟨le_of_not_ge hk, le_of_not_ge hk'⟩, rfl⟩
  obtain ⟨j,_,hj⟩ := (Ultrafilter.eventually_exists_mem_iff (P := fun j k => z k = j)
    (Set.finite_Icc a b)).mp h
  exact .inr (.inr ⟨j,hj⟩)

private theorem split_term {U : Ultrafilter ℕ} {d : ℕ} {m v : ℕ → ℕ}
    {x : ℝ} {s : ℕ → ℝ} (hd : 2 ≤ d) (hx : 0 < x)
    (hs : Tendsto (fun k => (d:ℝ)^(m k) / s k) (U : Filter ℕ) (𝓝 x))
    {B : ℝ} (hb : ∀ᶠ k in (U : Filter ℕ), (d:ℝ)^(v k) / s k ≤ B) :
    Tendsto (fun k => (d:ℝ)^(v k) / s k) (U : Filter ℕ) (𝓝 0) ∨
      ∃ j : ℤ, ∀ᶠ k in (U : Filter ℕ), (d:ℝ)^(v k) = (d:ℝ)^j * (d:ℝ)^(m k) := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d from hd)
  let z (k : ℕ) := (v k : ℤ) - m k
  have eq (k : ℕ) : (d:ℝ)^(v k) = (d:ℝ)^(z k) * (d:ℝ)^(m k) := by
    have h0 := (zero_lt_one.trans hd').ne'
    rw [show z k = _ from rfl,zpow_sub₀ h0,zpow_natCast,zpow_natCast,
      div_mul_cancel₀ _ (pow_ne_zero _ h0)]
  rcases offset_trichotomy U z with hlo|hhi|⟨j,hj⟩
  · left
    have h := tendsto_inv_atTop_zero.comp ((big_zpow hd').comp (tendsto_neg_atBot_atTop.comp hlo))
    have h' := h.mul hs
    rw [zero_mul] at h'
    refine h'.congr fun k => ?_
    simp only [Function.comp_apply, zpow_neg, inv_inv]
    rw [eq, mul_div_assoc]
  · have h := ((big_zpow hd').comp hhi).atTop_mul_pos hx hs
    obtain ⟨k,hk,hk'⟩ := (hb.and (h.eventually (eventually_gt_atTop B))).exists
    rw [eq, mul_div_assoc] at hk
    exact (not_lt_of_ge hk hk').elim
  · right
    exact ⟨j,hj.mono fun k hk => by rw [eq,hk]⟩

omit [Fintype ι] in
private theorem split_cons_cost (d : ι → ℕ) (i : ι) (v : ℕ) (Q : Multiset (ι × ℕ)) :
    cost d ((i,v) ::ₘ Q) = d i ^ v + cost d Q := by
  simp [cost]

private theorem split_list {U : Ultrafilter ℕ} {d : ι → ℕ} {m : ι → ℕ → ℕ}
    {x : ι → ℝ} {s : ℕ → ℝ} (hd : ∀ i, 2 ≤ d i) (hx : ∀ i, 0 < x i)
    (hs : ∀ i, Tendsto (fun k => (d i:ℝ)^(m i k) / s k) (U : Filter ℕ) (𝓝 (x i)))
    (hs₀ : ∀ k, 0 < s k) {B : ℝ} (D : ℕ) (Q : ℕ → Multiset (ι × ℕ))
    (hq : ∀ᶠ k in (U : Filter ℕ), (Q k).card ≤ D)
    (hb : ∀ᶠ k in (U : Filter ℕ), (cost d (Q k):ℝ) / s k ≤ B) :
    ∃ (A C : ℕ → Multiset (ι × ℕ)) (a : ι → ℚ), (∀ i, 0 ≤ a i) ∧
      Tendsto (fun k => (cost d (A k):ℝ) / s k) (U : Filter ℕ) (𝓝 0) ∧
      (∀ᶠ k in (U : Filter ℕ), Q k = A k + C k ∧
        (cost d (C k):ℝ) = ∑ i, (a i:ℝ) * (d i:ℝ)^(m i k) ∧
        ∀ p ∈ C k, a p.1 ≠ 0 ∧ ∃ j : ℤ, (d p.1:ℝ)^p.2 = (d p.1:ℝ)^j * (d p.1:ℝ)^(m p.1 k)) := by
  classical
  induction D using Nat.strong_induction_on generalizing Q with
  | ind D ih =>
    by_cases h0 : ∀ᶠ k in (U : Filter ℕ), Q k = 0
    · exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => le_rfl,
        by simp [cost],
        by filter_upwards [h0] with k hk; simp [cost,hk]⟩
    have hterm : ∀ᶠ k in (U : Filter ℕ), ∃ i : ι, ∃ v W, Q k = (i,v) ::ₘ W := by
      filter_upwards [Ultrafilter.eventually_not.mpr h0] with k hk
      obtain ⟨⟨i,v⟩,hmem⟩ := Multiset.exists_mem_of_ne_zero hk
      exact ⟨i,v,Multiset.exists_cons_of_mem hmem⟩
    obtain ⟨i,hi⟩ := (Ultrafilter.eventually_exists_iff
      (P := fun i k => ∃ v W, Q k = (i,v) ::ₘ W)).mp hterm
    choose v W hv using fun k => show ∃ v W, (∃ u M, Q k = (i,u) ::ₘ M) →
        Q k = (i,v) ::ₘ W from by
      by_cases h : ∃ u M, Q k = (i,u) ::ₘ M
      · obtain ⟨v,W,hW⟩ := h
        exact ⟨v,W, fun _ => hW⟩
      · exact ⟨0,0,fun h' => (h h').elim⟩
    have hhead : ∀ᶠ k in (U : Filter ℕ), Q k = (i,v k) ::ₘ W k :=
      hi.mono fun k hk => hv k hk
    have hw : ∀ᶠ k in (U : Filter ℕ), (W k).card + 1 ≤ D := by
      filter_upwards [hhead,hq] with k hk hk'
      rwa [hk, Multiset.card_cons] at hk'
    obtain ⟨k₀,h₀⟩ := hw.exists
    have hbounds : ∀ᶠ k in (U : Filter ℕ), (cost d (W k):ℝ) / s k ≤ B ∧
        (d i:ℝ)^(v k) / s k ≤ B := by
      filter_upwards [hhead,hb] with k hk hk'
      rw [hk,split_cons_cost,Nat.cast_add,Nat.cast_pow,add_div] at hk'
      have h1 : 0 ≤ (cost d (W k):ℝ) / s k := div_nonneg (Nat.cast_nonneg _) (hs₀ k).le
      have h2 : 0 ≤ (d i:ℝ)^(v k) / s k := div_nonneg (by positivity) (hs₀ k).le
      exact ⟨(le_add_of_nonneg_left h2).trans hk',(le_add_of_nonneg_right h1).trans hk'⟩
    obtain ⟨A,C,a,ha,hA,hr⟩ := ih (D-1) (by omega) W
      (hw.mono fun k hk => by omega) (hbounds.mono fun _ h => h.1)
    rcases split_term (hd i) (hx i) (hs i) (hbounds.mono fun _ h => h.2) with hsmall|⟨j,hj⟩
    · refine ⟨fun k => (i,v k) ::ₘ A k, C, a,ha,?_,?_⟩
      · have h := hsmall.add hA
        rw [zero_add] at h
        exact h.congr fun k => by rw [split_cons_cost,Nat.cast_add,Nat.cast_pow,add_div]
      · filter_upwards [hr,hhead] with k hk hk'
        exact ⟨by rw [hk',hk.1,Multiset.cons_add],hk.2⟩
    · let a' (l : ι) : ℚ := (if i = l then (d i:ℚ)^j else 0) + a l
      have hdpos : 0 < (d i:ℚ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (hd i))
      have hle (l : ι) : a l ≤ a' l := by
        unfold a'
        apply le_add_of_nonneg_left
        split
        · exact (zpow_pos hdpos _).le
        · exact le_rfl
      refine ⟨A,fun k => (i,v k) ::ₘ C k,a',fun l => (ha l).trans (hle l),hA,?_⟩
      filter_upwards [hr,hhead,hj] with k hk he hk'
      refine ⟨by rw [he,hk.1,Multiset.add_cons],?_,?_⟩
      · simp only [split_cons_cost, Nat.cast_add,Nat.cast_pow,hk',hk.2.1,a',
          Rat.cast_add, apply_ite (fun t : ℚ => (t:ℝ)), Rat.cast_zpow, Rat.cast_natCast,
          Rat.cast_zero, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
      · intro p hp
        rcases Multiset.mem_cons.mp hp with rfl|hp
        · exact ⟨ne_of_gt (by simp [a']; exact add_pos_of_pos_of_nonneg (zpow_pos hdpos j) (ha i)),
            j,hk'⟩
        · obtain ⟨hpn,hpt⟩ := hk.2.2 p hp
          exact ⟨((lt_of_le_of_ne (ha p.1) (Ne.symm hpn)).trans_le (hle p.1)).ne',hpt⟩

omit [Fintype ι] in
private theorem split_cost_plus (d : ι → ℕ) (A B : Multiset (ι × ℕ)) :
    cost d (A + B) = cost d A + cost d B := by
  simp [cost]

/-- A bounded number of powers representing T plus a suitable new power
must split as two exact costs, including all bounded offsets in the first.
If the second cost uses one term, its base cannot exceed the selected one. -/
theorem splitting (b : ℕ) (hb : 2 ≤ b) (d : ι → ℕ) (hd : ∀ i, 2 ≤ d i)
    (D T E : ℕ) :
    ∃ n : ℕ, ∀ Q : Multiset (ι × ℕ), Q.card ≤ D → ∀ e ≤ E, e + cost d Q = T + b^n →
      ∃ A B : Multiset (ι × ℕ), Q = A+B ∧ e + cost d A = T ∧ B ≠ 0 ∧
        (∀ p : ι × ℕ, B = {p} → d p.1 ≤ b) := by
  classical
  obtain ⟨n,m,x,hn,_,hx,hs,hphase⟩ := phase b hb d hd
  by_contra! hcontra
  choose Q hQ e he htot hbad using fun k => hcontra (n k)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let s (k : ℕ) := (b : ℝ)^(n k)
  have hb' : 1 < (b : ℝ) := by exact_mod_cast (show 1 < b from hb)
  have hs1 (k : ℕ) : 1 ≤ s k := one_le_pow₀ hb'.le
  have hs0 (k : ℕ) : 0 < s k := zero_lt_one.trans_le (hs1 k)
  have hsTop : Tendsto s (U : Filter ℕ) atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hb').comp hn).mono_left hu
  have hbnd : ∀ᶠ k in (U : Filter ℕ), (cost d (Q k) : ℝ) / s k ≤ (T:ℝ)+1 := by
    refine Eventually.of_forall fun k => ?_
    have ht : (cost d (Q k) : ℝ) ≤ (T:ℝ) + s k := by
      unfold s
      exact_mod_cast (Nat.le_add_left _ _).trans (htot k).le
    refine (div_le_div_of_nonneg_right ht (hs0 k).le).trans ?_
    rw [add_div, div_self (hs0 k).ne']
    exact add_le_add_left (div_le_self (Nat.cast_nonneg _) (hs1 k)) _
  obtain ⟨A,B,a,ha,hA,hAB⟩ := split_list hd hx (fun i => (hs i).mono_left hu) hs0 D Q
    (Eventually.of_forall hQ) hbnd
  have he0 : Tendsto (fun k => (e k:ℝ) / s k) (U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (fun k => div_nonneg (Nat.cast_nonneg _) (hs0 k).le)
      (fun k => div_le_div_of_nonneg_right (Nat.cast_le.mpr (he k)) (hs0 k).le)
      (tendsto_const_nhds.div_atTop hsTop)
  have hL : Tendsto (fun k => (cost d (B k):ℝ) / s k) (U : Filter ℕ) (𝓝 1) := by
    have hR := ((((tendsto_const_nhds (x := (T:ℝ))).div_atTop hsTop).add_const 1).sub he0).sub hA
    rw [zero_add, sub_zero, sub_zero] at hR
    refine hR.congr' ?_
    filter_upwards [hAB] with k hk
    have ht : (e k:ℝ) + ((cost d (A k):ℝ) + (cost d (B k):ℝ)) = T + s k := by
      have heq := htot k
      rw [hk.1, split_cost_plus] at heq
      unfold s
      exact_mod_cast heq
    have heq := congrArg (fun y : ℝ => y / s k) ht
    simp only [add_div, div_self (hs0 k).ne'] at heq
    linarith only [heq]
  have hL' : Tendsto (fun k => (cost d (B k):ℝ) / s k) (U : Filter ℕ)
      (𝓝 (∑ i, (a i:ℝ) * x i)) := by
    refine (tendsto_finsetSum Finset.univ
      (fun i _ => ((hs i).mono_left hu).const_mul (a i : ℝ))).congr' ?_
    filter_upwards [hAB] with k hk
    rw [hk.2.1, Finset.sum_div]
    simp only [s,mul_div_assoc]
  have heq := tendsto_nhds_unique hL' hL
  have hfix := hphase a ha heq
  have haex : ∀ᶠ k in (U : Filter ℕ), ∀ i, a i ≠ 0 →
      (d i:ℝ)^(m i k) / s k = x i := by
    refine eventually_all.mpr (fun i => ?_)
    by_cases h : a i = 0
    · exact Eventually.of_forall fun k hi => (hi h).elim
    exact ((hfix i h).1.filter_mono hu).mono (fun k hk _ => hk)
  obtain ⟨k,hk,hk'⟩ := (hAB.and haex).exists
  have hlead : (cost d (B k):ℝ) / s k = 1 := by
    rw [hk.2.1,Finset.sum_div,← heq]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : a i = 0
    · simp [hi]
    rw [mul_div_assoc,hk' i hi]
  have hlead' : cost d (B k) = b ^ (n k) := by
    have h := (div_eq_iff (hs0 k).ne').mp hlead
    rw [one_mul] at h
    unfold s at h
    exact_mod_cast h
  have hsmall : e k + cost d (A k) = T := by
    have ht := htot k
    rw [hk.1,split_cost_plus,hlead',← Nat.add_assoc] at ht
    exact Nat.add_right_cancel ht
  have hbne : B k ≠ 0 := by
    intro hz
    rw [hz] at hlead'
    exact (pow_ne_zero _ (show b ≠ 0 by omega)) (by simpa [cost] using hlead'.symm)
  obtain ⟨p,hp',hpbig⟩ := hbad k (A k) (B k) hk.1 hsmall hbne
  obtain ⟨hnz,j,hj⟩ := hk.2.2 p (by simp [hp'])
  have he1 : x p.1 * (d p.1 : ℝ)^j = 1 := by
    rw [← hk' _ hnz,mul_comm,← mul_div_assoc,← hj]
    rw [hp'] at hlead
    simpa [cost] using hlead
  exact not_lt_of_ge ((hfix _ hnz).2 j he1) hpbig

end
end Fred
