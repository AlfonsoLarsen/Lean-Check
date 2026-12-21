module

public import Kepler.Tail
public import Kepler.IndexBudget

/-! The first omitted reciprocal Fibonacci number determines the normalized tail. -/

@[expose] public section

open Filter Topology
namespace Kepler.Fib

noncomputable def fibTerm (i : ℕ) : ℝ := 1 / (Nat.fib (idx i) : ℝ)

noncomputable def fibSum : ℝ := ∑' i, fibTerm i

noncomputable def Y (k : ℕ) : ℝ :=
  (fibSum - ∑ i ∈ Finset.range k, fibTerm i) / Real.sqrt 5

theorem fibTerm_summable : Summable fibTerm := series_summable idx_strictMono

theorem Y_eq_tsum (k : ℕ) :
    Y k = ∑' i, fibTerm (i + k) / Real.sqrt 5 := by
  rw [Y, fibSum, ← fibTerm_summable.sum_add_tsum_nat_add k, add_sub_cancel_left, tsum_div_const]

theorem Y_nonneg (k : ℕ) : 0 ≤ Y k := by
  rw [Y_eq_tsum]
  exact tsum_nonneg (fun i => by unfold fibTerm; positivity)

theorem Y_sub_window (k m : ℕ) :
    Y k - ∑ j ∈ Finset.range m, fibTerm (k + j) / Real.sqrt 5 = Y (k + m) := by
  unfold Y
  rw [Finset.sum_range_add]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  ring

theorem Y_succ (k : ℕ) : Y k = fibTerm k / Real.sqrt 5 + Y (k + 1) := by
  rw [← Y_sub_window k 1]
  simp

theorem idx_shift_ge (k i : ℕ) : idx k + i ≤ idx (i + k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := idx_strictMono (show i + k < i.succ + k by omega)
    exact lt_of_le_of_lt ih h

/-- A geometric majorant with the first index of the tail kept in the exponent. -/
theorem Y_le (k : ℕ) : Y k ≤ t ^ idx k * (1 - t)⁻¹ / (1 - t) := by
  have hs := ((summable_nat_add_iff k).mpr fibTerm_summable).div_const (Real.sqrt 5)
  have hg := ((summable_geometric_of_lt_one t_pos.le t_lt_one).mul_left
    (t ^ idx k)).div_const (1 - t)
  rw [Y_eq_tsum, ← tsum_geometric_of_lt_one t_pos.le t_lt_one, ← tsum_mul_left, ← tsum_div_const]
  refine hs.tsum_le_tsum (fun i => ?_) hg
  have hn : 0 < idx (i + k) := lt_of_lt_of_le (by decide : 0 < 2) (idx_ge_two _)
  rw [fibTerm, binet_recip _ hn, ← pow_add]
  exact (div_le_div_of_nonneg_left (pow_nonneg t_pos.le _) (sub_pos.mpr t_lt_one)
    (denom_ge _ hn)).trans (div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one t_pos.le t_lt_one.le (idx_shift_ge k i)) (sub_pos.mpr t_lt_one).le)

theorem idx_gap_tendsto :
    Tendsto (fun k => idx (k + 1) - idx k) atTop atTop := by
  refine tendsto_atTop.mpr fun M => ?_
  filter_upwards [tendsto_atTop.mp idx_tendsto (2*M+1)] with k hk
  have := (idx_next_bounds k).1
  omega

/-- All terms strictly after the first one are negligible on the first scale. -/
theorem Y_succ_scaled :
    Tendsto (fun k => Y (k + 1) / t ^ idx k) atTop (𝓝 0) := by
  let C := (1 - t)⁻¹ / (1 - t)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one t_pos.le t_lt_one
  have hup : Tendsto (fun k => t ^ (idx (k + 1) - idx k) * C) atTop (𝓝 0) := by
    simpa using (ht.comp idx_gap_tendsto).mul_const C
  refine squeeze_zero (fun k => div_nonneg (Y_nonneg _) (pow_nonneg t_pos.le _)) (fun k => ?_) hup
  apply (div_le_div_of_nonneg_right (Y_le (k + 1)) (pow_nonneg t_pos.le (idx k))).trans
  rw [pow_sub₀ t t_pos.ne' (idx_strictMono.monotone (Nat.le_succ k))]
  unfold C
  simp only [div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem fibTerm_scaled :
    Tendsto (fun k => fibTerm k / Real.sqrt 5 / t ^ idx k) atTop (𝓝 1) := by
  have h2 : Tendsto (fun k => 2 * idx k) atTop atTop :=
    tendsto_atTop_mono (fun k => by omega) idx_tendsto
  have he : Tendsto (fun k => (-1 : ℝ) ^ idx k * t ^ (2 * idx k)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    simp only [Function.comp_def, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg
      (pow_nonneg t_pos.le _)]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one t_pos.le t_lt_one).comp h2
  have hd : Tendsto (fun k => 1 - (-1 : ℝ)^idx k * t^(2 * idx k)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub he
  have hi := hd.inv₀ one_ne_zero
  rw [inv_one] at hi
  refine hi.congr' (Eventually.of_forall fun k => ?_)
  have hn : 0 < idx k := lt_of_lt_of_le (by decide : 0 < 2) (idx_ge_two _)
  dsimp only
  rw [fibTerm, binet_recip _ hn, div_right_comm, div_self (pow_ne_zero _ t_pos.ne'), one_div]

theorem Y_scaled : Tendsto (fun k => Y k / t ^ idx k) atTop (𝓝 1) := by
  have h := fibTerm_scaled.add Y_succ_scaled
  rw [add_zero] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [Y_succ k, add_div]

/-- The window error on the frozen subsequence has a positive, explicit leading coefficient. -/
theorem first_omitted (L : ℕ) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hf : ∀ n j : ℕ, j ≤ L+1 → offset L (σ n) j = offset L (σ 0) j ∧
      idx (σ n + j) % 2 = idx (σ 0 + j) % 2) :
    Tendsto (fun n =>
      (Y (σ n) - ∑ j ∈ Finset.range (L+1), fibTerm (σ n + j) / Real.sqrt 5) /
        (t ^ step L (σ n)) ^ weight L (L+1)) atTop
      (𝓝 (t ^ offset L (σ 0) (L+1))) := by
  have h := (Y_scaled.comp (hσ.add_const (L+1)).tendsto_atTop).mul_const
    (t ^ offset L (σ 0) (L+1))
  rw [one_mul] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_def]
  rw [Y_sub_window, idx_decomp (σ n) (le_refl (L+1)), (hf n (L+1) le_rfl).1,
    pow_add, pow_mul, div_mul_eq_div_div, div_mul_cancel₀ _ (pow_ne_zero _ t_pos.ne')]

end Kepler.Fib
