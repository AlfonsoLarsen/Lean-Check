module
public import Core

@[expose] public section


/-! Identification of the block limit with the ordinary digit concatenation. -/

open Filter Topology Finset Digital.Blocks
noncomputable section
namespace Seam

/-- Concatenate the base-ten words for 1^(m+1), 2^(m+1), ... without padding. -/
def concat (m : ℕ) : ℝ :=
  ∑' i : ℕ, (((i+1:ℕ)^(m+1) : ℕ) : ℝ) /
    (10 : ℝ)^(∑ j ∈ Finset.range (i+1), (Nat.log 10 ((j+1)^(m+1)) + 1))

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

private theorem sum_to_limit (m : ℕ)
    (hconv : Tendsto (fun k => (blockPrefix (fun n => (n:ℚ)^(m+1))
      (threshold 10 (m+1) (by omega)) 10 k : ℝ)) atTop (𝓝 (decimal m))) :
    HasSum (term m) (decimal m) := by
  let partialSum := fun n : ℕ => ∑ i ∈ range n, term m i
  have hp (i : ℕ) : 0 ≤ term m i := by unfold term; positivity
  have hmono : Monotone partialSum := by
    apply monotone_nat_of_le_succ
    intro n
    dsimp [partialSum]
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (hp n)
  have hs : Tendsto (fun k => partialSum (count m k)) atTop (𝓝 (decimal m)) :=
    hconv.congr (prefix_digits m)
  apply (hasSum_iff_tendsto_nat_of_nonneg hp _).mpr
  change Tendsto partialSum atTop (𝓝 (decimal m))
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨k,hk⟩ := (hs.eventually (lt_mem_nhds hx)).exists
    filter_upwards [eventually_ge_atTop (count m k)] with n hn
    exact lt_of_lt_of_le hk (hmono hn)
  · intro x hx
    apply Eventually.of_forall
    intro n
    obtain ⟨k,hk,hn⟩ := ((hs.eventually (gt_mem_nhds hx)).and (count_large m n)).exists
    exact lt_of_le_of_lt (hmono hn) hk

theorem concat_hasSum (m : ℕ) (_hm : m ≤ 1)
    (hconv : Tendsto (fun k => (Digital.Blocks.blockPrefix (fun n => (n:ℚ)^(m+1))
      (Digital.Blocks.threshold 10 (m+1) (by omega)) 10 k : ℝ)) atTop (𝓝 (decimal m))) :
    HasSum (fun i : ℕ => (((i+1:ℕ)^(m+1) : ℕ) : ℝ) /
      (10 : ℝ)^(∑ j ∈ Finset.range (i+1), (Nat.log 10 ((j+1)^(m+1)) + 1)))
      (decimal m) :=
  sum_to_limit m hconv

theorem concat_eq (m : ℕ) (hm : m ≤ 1)
    (hconv : Tendsto (fun k => (Digital.Blocks.blockPrefix (fun n => (n:ℚ)^(m+1))
      (Digital.Blocks.threshold 10 (m+1) (by omega)) 10 k : ℝ)) atTop (𝓝 (decimal m))) :
    concat m = decimal m :=
  (concat_hasSum m hm hconv).tsum_eq

end Seam
