module

public import PolySeam.Slot
public import PolySeam.Words

@[expose] public section
noncomputable section
namespace PolySeam
open Filter Topology

variable {ι : Type} {b : ℕ} (S : ι → Stream b)

theorem target_first (hb : 1 < b) (l : List (ι × ℤ)) :
    Tendsto (fun n => (target S l n : ℝ) / radixScale b n) atTop
      (𝓝 ((l.map (weight S)).sum)) := by
  induction l with
  | nil => simp [target, cost, realize]
  | cons x l ih =>
    simpa only [target, realize, cost, weight, List.map_cons, List.sum_cons,
      Nat.cast_add, add_div] using (((S x.1).first hb x.2).add ih)

theorem target_second (l : List (ι × ℤ)) :
    Tendsto (fun n => ((target S l n : ℝ) - (l.map (weight S)).sum * radixScale b n) /
      (b:ℝ)^n) atTop (𝓝 ((l.map (correction S)).sum)) := by
  induction l with
  | nil => simp [target, cost, realize]
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (((S x.1).asymp x.2).add ih).congr' (Eventually.of_forall fun n => ?_)
    simp only [target, realize, cost, weight, List.map_cons, List.sum_cons, Nat.cast_add]
    ring

theorem collect_words [Finite ι] (hb : 1 < b)
    (U : Ultrafilter ℕ) (N : ℕ → ℕ) (hN : Tendsto N U atTop) (K : ℝ)
    (q : ℕ) (v : ℕ → List (ι × ℕ))
    (hlen : ∀ᶠ n in U, (v n).length ≤ q)
    (hbd : ∀ᶠ n in U, (cost S (v n) : ℝ) / radixScale b (N n) ≤ K) :
    ∃ s : List (ι × ℤ),
      Tendsto (fun n => (cost S (v n) : ℝ) / radixScale b (N n)) U
        (𝓝 ((s.map (weight S)).sum)) ∧
      ∀ᶠ n in U, (realize S (N n) s).Sublist (v n) := by
  induction q generalizing v with
  | zero =>
    refine ⟨[], ?_, Eventually.of_forall (fun _ => List.nil_sublist _)⟩
    simp only [List.map_nil, List.sum_nil]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlen] with n hn
    simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hn), cost]
  | succ q ih =>
    by_cases hn : ∀ᶠ n in U, v n = []
    · refine ⟨[], ?_, Eventually.of_forall (fun _ => List.nil_sublist _)⟩
      simp only [List.map_nil, List.sum_nil]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hn] with n hn'
      simp [hn', cost]
    have hn' := Ultrafilter.eventually_not.mpr hn
    have he : ∀ᶠ n in U, ∃ i ∈ (Set.univ : Set ι), ∃ j, v n = (i,j) :: (v n).tail := by
      filter_upwards [hn'] with n h
      cases hv : v n with
      | nil => exact False.elim (h hv)
      | cons x t => exact ⟨x.1, Set.mem_univ _, x.2, rfl⟩
    obtain ⟨i, _, hi⟩ := (Ultrafilter.eventually_exists_mem_iff Set.finite_univ).mp he
    let f (n : ℕ) := ((v n).headD (i,0)).2
    let t (n : ℕ) := (v n).tail
    have hv : ∀ᶠ n in U, v n = (i,f n) :: t n := by
      filter_upwards [hi] with n hn'
      obtain ⟨j, hj⟩ := hn'
      have : f n = j := by unfold f; rw [hj]; rfl
      rw [this]
      exact hj
    have hl : ∀ᶠ n in U, (t n).length ≤ q := by
      filter_upwards [hv, hlen] with n h h'
      simpa [h] using h'
    have hbnd : ∀ᶠ n in U,
        ((S i).len (f n) : ℝ) / radixScale b (N n) ≤ K ∧
        (cost S (t n) : ℝ) / radixScale b (N n) ≤ K := by
      filter_upwards [hv,hbd] with n h h'
      rw [h, cost_cons, Nat.cast_add] at h'
      have hpos : 0 ≤ radixScale b (N n) := by unfold radixScale; positivity
      constructor
      · exact le_trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hpos) h'
      · exact le_trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hpos) h'
    obtain ⟨s,hs,hsub⟩ := ih t hl (hbnd.mono (fun _ h => h.2))
    rcases (S i).classify hb U N f hN K (hbnd.mono (fun _ h => h.1)) with h0 | ⟨k,hk⟩
    · refine ⟨s, ?_, ?_⟩
      · have hz := h0.add hs
        rw [zero_add] at hz
        refine hz.congr' ?_
        filter_upwards [hv] with n h
        simp [h, add_div]
      · filter_upwards [hv,hsub] with n h h'
        rw [h]
        exact h'.cons _
    · refine ⟨(i,k) :: s, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        refine ((((S i).first hb k).comp hN).add hs).congr' ?_
        filter_upwards [hv,hk] with n h h'
        simp [h, h', add_div]
      · filter_upwards [hv,hsub,hk] with n h h' h''
        rw [h,h'']
        exact h'.cons_cons _

end PolySeam
end
