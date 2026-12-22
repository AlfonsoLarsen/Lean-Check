module
public import Digits

@[expose] public section


/-! Unconditional convergence for every exponent. The finite digit lemmas below
are adapted from Note VII, Digits.lean, with the same decimal definition. -/

open Filter Topology Finset Digital.Blocks
noncomputable section
namespace PowerSeam
open Seam

private def firstTerm (m : ℕ) := threshold 10 (m+1) (by omega)
private def count (m k : ℕ) := firstTerm m k - 1
private def pos (m n : ℕ) := ∑ j ∈ range n, (Nat.log 10 ((j+1)^(m+1)) + 1)
private def term (m i : ℕ) : ℝ := (((i+1:ℕ)^(m+1) : ℕ) : ℝ) / (10:ℝ)^pos m (i+1)

private theorem first_pos (m h : ℕ) : 0 < firstTerm m h :=
  threshold_pos _ _ (by decide) (by omega) _

private theorem count_zero (m : ℕ) : count m 0 = 0 := by
  have h : firstTerm m 0 ≤ 1 := by
    unfold firstTerm
    rw [threshold_le_iff, pow_zero, one_pow]
  unfold count
  omega

private theorem count_succ (m k : ℕ) :
    count m (k+1) = count m k + (firstTerm m (k+1) - firstTerm m k) := by
  have hpos := first_pos m k
  have hmon : firstTerm m k ≤ firstTerm m (k+1) :=
    threshold_mono _ _ (by decide) (by omega) (Nat.le_succ _)
  unfold count
  omega

private theorem shift (m k j : ℕ) : count m k + j + 1 = firstTerm m k + j := by
  have hpos := first_pos m k
  unfold count
  omega

private theorem digits_in_block (m k j : ℕ)
    (hj : j < firstTerm m (k+1) - firstTerm m k) :
    Nat.log 10 ((count m k + j + 1)^(m+1)) = k := by
  rw [shift]
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [← threshold_le_iff _ _ (by omega)]
    exact Nat.le_add_right _ _
  · rw [← not_le, ← threshold_le_iff _ _ (by omega)]
    change ¬firstTerm m (k+1) ≤ firstTerm m k + j
    omega

private theorem pos_in_block (m k i : ℕ)
    (hi : i ≤ firstTerm m (k+1) - firstTerm m k) :
    pos m (count m k + i) = pos m (count m k) + (k+1)*i := by
  unfold pos
  rw [sum_range_add]
  congr 1
  calc
    _ = ∑ _j ∈ range i, (k+1) := by
      apply sum_congr rfl
      intro j hj
      rw [digits_in_block m k j ((mem_range.mp hj).trans_le hi)]
    _ = (k+1)*i := by simp [Nat.mul_comm]

private theorem pos_eq_len (m k : ℕ) : pos m (count m k) = len m k := by
  induction k with
  | zero => simp [count_zero, pos, len, width]
  | succ k ih =>
    rw [count_succ, pos_in_block m k _ le_rfl, ih]
    exact (width_succ _ _).symm

private theorem prefix_digits (m k : ℕ) :
    (blockPrefix (fun n => (n:ℚ)^(m+1)) (firstTerm m) 10 k : ℝ) =
    ∑ i ∈ range (count m k), term m i := by
  induction k with
  | zero => simp [blockPrefix, count_zero]
  | succ k ih =>
    unfold blockPrefix at *
    rw [sum_range_succ, Rat.cast_add, ih, count_succ, sum_range_add]
    congr 1
    rw [sum_div, Rat.cast_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : j+1 ≤ firstTerm m (k+1) - firstTerm m k := mem_range.mp hj
    unfold term
    rw [Nat.add_assoc (count m k) j 1, pos_in_block m k (j+1) hj', pos_eq_len]
    rw [← Nat.add_assoc (count m k) j 1, shift]
    rw [pow_add (10:ℝ) (len m k), pow_mul (10:ℝ) (k+1) (j+1)]
    push_cast
    simp only [div_div, len, firstTerm]
    ring

private theorem count_large (m i : ℕ) : ∀ᶠ k : ℕ in atTop, i ≤ count m k := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (10:ℕ))
  filter_upwards [ht.eventually (eventually_gt_atTop (i^(m+1)))] with k hk
  have h : ¬ firstTerm m k ≤ i := by
    unfold firstTerm
    rw [threshold_le_iff]
    exact not_le_of_gt hk
  unfold count
  omega

private theorem pos_ge (m i : ℕ) : i ≤ pos m i := by
  induction i with
  | zero => omega
  | succ i ih =>
    unfold pos at *
    rw [sum_range_succ]
    omega

/-- Each word contributes at most the place value preceding that word. -/
private theorem term_bound (m i : ℕ) : term m i ≤ ((10:ℝ)⁻¹)^i := by
  let a := (i+1)^(m+1)
  have hnat : a < (10:ℕ)^(Nat.log 10 a + 1) :=
    Nat.lt_pow_succ_log_self (by decide) a
  have hr : (a : ℝ) ≤ (10:ℝ)^(Nat.log 10 a + 1) := by exact_mod_cast hnat.le
  have step : pos m (i+1) = pos m i + (Nat.log 10 a + 1) := by
    unfold pos
    exact sum_range_succ _ _
  change (a : ℝ) / (10:ℝ)^pos m (i+1) ≤ _
  rw [step, pow_add, inv_pow, ← one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul, mul_comm (a:ℝ)]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (pos_ge m i))
    hr (by positivity) (by positivity)

private theorem sum_exists (m : ℕ) : Summable (term m) :=
  Summable.of_nonneg_of_le (fun i => by unfold term; positivity) (term_bound m)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- The decimal in Theorem 1 uses the positive powers. Index m denotes exponent m+1. -/
theorem concat_hasSum (m : ℕ) :
    HasSum (fun i : ℕ => (((i+1:ℕ)^(m+1) : ℕ) : ℝ) /
      (10 : ℝ)^(∑ j ∈ Finset.range (i+1), (Nat.log 10 ((j+1)^(m+1)) + 1)))
      (Seam.concat m) :=
  (sum_exists m).hasSum

theorem prefix_limit (m : ℕ) :
    Tendsto (fun k => (blockPrefix (fun n => (n:ℚ)^(m+1))
      (threshold 10 (m+1) (by omega)) 10 k : ℝ)) atTop (𝓝 (Seam.concat m)) := by
  have ht : Tendsto (count m) atTop atTop := tendsto_atTop.2 (count_large m)
  have hs : HasSum (term m) (Seam.concat m) := concat_hasSum m
  exact (hs.tendsto_sum_nat.comp ht).congr (fun k => (prefix_digits m k).symm)

theorem concat_eq (m : ℕ) : Seam.concat m = Seam.decimal m :=
  (prefix_limit m).limUnder_eq.symm

/-- The basic lower bound on length, valid even at a repeated position. -/
theorem threshold_width (m h : ℕ) :
    threshold 10 (m+1) (by omega) h - 1 ≤ Seam.len m h := by
  change count m h ≤ Seam.len m h
  rw [← pos_eq_len]
  exact pos_ge _ _

theorem len_tendsto (m : ℕ) : Tendsto (Seam.len m) atTop atTop := by
  apply tendsto_atTop.2
  intro i
  filter_upwards [count_large m i] with k hk
  exact hk.trans (threshold_width m k)

end PowerSeam
end

#print axioms PowerSeam.concat_hasSum
#print axioms PowerSeam.prefix_limit
#print axioms PowerSeam.concat_eq
#print axioms PowerSeam.threshold_width
#print axioms PowerSeam.len_tendsto
