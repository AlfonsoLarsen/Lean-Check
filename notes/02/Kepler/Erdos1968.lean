module

public import Kepler.Separation
public import Kepler.Uniform

/-!
# The Lambert subseries with summable reciprocal support

This is the common-shift argument of §2.2. After fixing Q, pick a second finite set
and take T divisible by every exponent in it. The remaining rows are covered by
the uniform bound. This avoids a separate asymptotic density lemma.
-/

@[expose] public section

open Filter Finset Topology
noncomputable section
namespace Kepler

theorem small_tail {ι : Type*} {f : ι → ℝ} (h : Summable f) {δ : ℝ} (hd : 0 < δ) :
    ∃ s : Finset ι, ∀ u : Finset ι, s ⊆ u → (∑' i, f i) - ∑ i ∈ u, f i < δ := by
  have ht : Tendsto (fun u : Finset ι => ∑ i ∈ u, f i) atTop (𝓝 (∑' i, f i)) := h.hasSum
  obtain ⟨s, hs⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht δ hd)
  refine ⟨s, fun u hu => ?_⟩
  have hu' := hs u hu
  rw [dist_comm, Real.dist_eq] at hu'
  exact (le_abs_self _).trans_lt hu'

/-- The total remainder can have arbitrarily small mean on a finite progression. -/
theorem small_mean {b : ℕ} {A : Set ℕ} (hb : 2 ≤ b) (ha : ∀ a ∈ A, 0 < a)
    (hm : Summable (fun a : A => 1 / (a.val : ℝ))) {ε : ℝ} (he : 0 < ε) :
    ∃ Q T : ℕ, 0 < Q ∧ 0 < T ∧
      (∑ t ∈ range T, ∑' a : A, remRow b a.val (Q * (t+1))) < (T : ℝ) * ε := by
  classical
  let f (a : A) : ℝ := 1 / (a.val : ℝ)
  have hf : Summable f := hm
  obtain ⟨s, hs⟩ := small_tail hf (half_pos he)
  let Q := ∏ a ∈ s, a.val
  have hQ : 0 < Q := Finset.prod_pos (fun a _ => ha a.val a.property)
  let C : ℝ := 3 * Q
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨w, hw⟩ := small_tail hf (div_pos (half_pos he) hc)
  let u := s ∪ w
  have hsu : s ⊆ u := subset_union_left
  have hwu : w ⊆ u := subset_union_right
  let T := ∏ a ∈ u, a.val
  have hT : 0 < T := Finset.prod_pos (fun a _ => ha a.val a.property)
  have hTr : 0 < (T : ℝ) := by exact_mod_cast hT
  refine ⟨Q,T,hQ,hT,?_⟩
  let R (t : ℕ) (a : A) := remRow b a.val (Q * (t+1))
  let G (a : A) := ∑ t ∈ range T, R t a
  have hR : ∀ t ∈ range T, Summable (R t) :=
    fun t _ => remRow_summable hb ha (row_summable hb ha hm) _
  have hG : Summable G := summable_sum hR
  have hzero (a : A) (has : a ∈ s) : G a = 0 := by
    have hd : a.val ∣ Q := Finset.dvd_prod_of_mem (fun x : A => x.val) has
    apply Finset.sum_eq_zero
    intro t _
    have hmod := Nat.mod_eq_zero_of_dvd (hd.trans (Nat.dvd_mul_right Q (t+1)))
    simp [R, remRow, hmod]
  have hhead : ∑ a ∈ u, G a < (T : ℝ) * (ε/2) := by
    have hmass : ∑ a ∈ u \ s, f a < ε/2 := by
      rw [sum_sdiff_eq_sub hsu]
      have hle := hf.sum_le_tsum u (fun a _ => by unfold f; positivity)
      exact (sub_le_sub hle le_rfl).trans_lt (hs s (Finset.Subset.refl _))
    have hzs : ∑ a ∈ s, G a = 0 := Finset.sum_eq_zero hzero
    rw [← sum_sdiff hsu, hzs, add_zero]
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hmass hTr)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a hau
    have hd : a.val ∣ T := Finset.dvd_prod_of_mem (fun x : A => x.val) (mem_sdiff.mp hau).1
    simpa only [G, R, f, ← mul_div_assoc, mul_one] using
      (sum_rem_period (Q := Q) hb (ha a.val a.property) hd)
  have htail : (∑' a : ↥(↑u : Set A)ᶜ, G a.val) < (T : ℝ) * (ε/2) := by
    have hf' : Summable (fun a : ↥(↑u : Set A)ᶜ => f a.val) := hf.subtype _
    have hG' : Summable (fun a : ↥(↑u : Set A)ᶜ => G a.val) := hG.subtype _
    have hmass := hw u hwu
    rw [← hf.sum_add_tsum_compl (s := u), add_sub_cancel_left] at hmass
    have hmul := (lt_div_iff₀ hc).mp hmass
    rw [mul_comm _ C] at hmul
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hmul hTr)
    rw [← mul_assoc, ← tsum_mul_left]
    refine hG'.tsum_le_tsum ?_ (hf'.mul_left _)
    intro a
    have hh := sum_rem_uniform (T := T) hb (ha a.val.val a.val.property) hQ
    change G a.val ≤ (T : ℝ) * C * f a.val
    unfold f
    rw [← mul_div_assoc, mul_one, mul_comm (T : ℝ) C]
    exact hh
  change (∑ t ∈ range T, ∑' a : A, R t a) < _
  rw [← Summable.tsum_finsetSum hR]
  change (∑' a, G a) < _
  rw [← hG.sum_add_tsum_compl (s := u)]
  linarith

/-- Erdős's 1968 control, in the finite reciprocal mass version without coprimality. -/
theorem erdos1968 {b : ℕ} {A : Set ℕ} (hb : 2 ≤ b) (ha : ∀ a ∈ A, 0 < a)
    (hi : A.Infinite) (hm : Summable (fun a : A => 1 / (a.val : ℝ))) :
    Irrational (∑' a : A, (1 : ℝ) / ((b : ℝ)^a.val - 1)) := by
  by_contra hr
  obtain ⟨ε, he, hsep⟩ := separation hb ha hi (row_summable hb ha hm) hr
  obtain ⟨Q,T,hQ,_,hmean⟩ := small_mean hb ha hm he
  apply (not_le.mpr hmean)
  calc
    (T : ℝ) * ε = ∑ _t ∈ range T, ε := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum fun t _ => hsep _ (Nat.mul_pos hQ (Nat.succ_pos t))

end Kepler
