module

public import Seam.Main

/-! Exact controls on integer-ratio orbits. The two-orbit identity is stated
as the sum of disjoint tails and the separate term at index 3. -/

@[expose] public section
open Filter Topology
namespace Star

/-- The equality is a genuine telescoping series on a geometric orbit. -/
theorem millin_tail (m : ℕ) (hm : 0 < m) :
    HasSum (fun j : ℕ => 1 / (Nat.fib (m * 2^(j+1)) : ℝ))
      (Real.sqrt 5 * (Real.goldenRatio⁻¹)^(2*m) / (1 - (Real.goldenRatio⁻¹)^(2*m))) := by
  let t := Real.goldenRatio⁻¹
  have ht : 0 < t := inv_pos.mpr (zero_lt_one.trans Real.one_lt_goldenRatio)
  have ht1 : t < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  let v := fun j : ℕ => m * 2^(j+1)
  let x := fun j => t ^ v j
  let f := fun j => Real.sqrt 5 * x j / (1 - x j)
  have hx (j) : 0 < x j := pow_pos ht _
  have hx1 (j) : x j < 1 := pow_lt_one₀ ht.le ht1 (Nat.mul_pos hm (by positivity)).ne'
  have hsq (j) : x (j+1) = (x j)^2 := by
    unfold x v
    rw [pow_succ 2 (j+1), ← mul_assoc, pow_mul]
  have step (j) : 1 / (Nat.fib (v j) : ℝ) = f j - f (j+1) := by
    have he : Even (v j) := by
      unfold v
      rw [pow_succ, ← mul_assoc]
      exact even_two.mul_left _
    rw [Seam.fibonacci_law.reciprocal, he.neg_one_pow, one_mul, one_mul]
    change Real.sqrt 5 * (x j / (1 - (x j)^2)) = _
    unfold f
    rw [hsq]
    have h1 := (sub_pos.mpr (hx1 j)).ne'
    have h2 := (sub_pos.mpr (pow_lt_one₀ (hx j).le (hx1 j) (by decide : 2 ≠ 0))).ne'
    field_simp
    ring
  have hv : StrictMono v := fun _ _ h => Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (by decide) (Nat.succ_lt_succ h)) hm
  have ht' : Tendsto x atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht1).comp hv.tendsto_atTop
  have hf : Tendsto f atTop (𝓝 0) := by
    have hh := (ht'.const_mul (Real.sqrt 5)).div (ht'.const_sub 1) (by simp)
    rw [mul_zero,zero_div] at hh
    exact hh
  have h0 : f 0 = Real.sqrt 5 * (Real.goldenRatio⁻¹)^(2*m) /
      (1 - (Real.goldenRatio⁻¹)^(2*m)) := by
    simp only [f, x, v, zero_add, pow_one, Nat.mul_comm m 2, t]
  rw [← h0, hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity)]
  have h := hf.const_sub (f 0)
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  change f 0 - f n = ∑ j ∈ Finset.range n, 1 / (Nat.fib (v j) : ℝ)
  simp only [step, Finset.sum_range_sub']

theorem millin_tail_phi (m : ℕ) (hm : 0 < m) :
    (∑' j : ℕ, 1 / (Nat.fib (m * 2^(j+1)) : ℝ)) =
      Real.sqrt 5 / (Real.goldenRatio^(2*m) - 1) := by
  have hpos : 0 < Real.goldenRatio := zero_lt_one.trans Real.one_lt_goldenRatio
  have hn : Real.goldenRatio^(2*m) ≠ 0 := (pow_pos hpos _).ne'
  rw [(millin_tail m hm).tsum_eq, inv_pow, ← div_eq_mul_inv,
    ← one_div, one_sub_div hn, div_div_div_cancel_right₀ hn]

theorem millin_one :
    (∑' j : ℕ, 1 / (Nat.fib (2^(j+1)) : ℝ)) = (5 - Real.sqrt 5) / 2 := by
  have h := millin_tail_phi 1 Nat.one_pos
  rw [mul_one, Real.goldenRatio_sq, add_sub_cancel_right] at h
  simp only [one_mul] at h
  rw [h, div_eq_iff (zero_lt_one.trans Real.one_lt_goldenRatio).ne', Real.goldenRatio]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  nlinarith only [hs]

theorem millin_three :
    (∑' j : ℕ, 1 / (Nat.fib (3 * 2^(j+1)) : ℝ)) = (5 - 2 * Real.sqrt 5) / 4 := by
  have h6 : Real.goldenRatio ^ (2*3) = 8 * Real.goldenRatio + 5 := by
    have h3 : Real.goldenRatio^3 = 2 * Real.goldenRatio + 1 := by
      rw [pow_succ, Real.goldenRatio_sq]
      nlinarith only [Real.goldenRatio_sq]
    rw [Nat.mul_comm, pow_mul, h3]
    nlinarith only [Real.goldenRatio_sq]
  have hn : 0 < 8 * Real.goldenRatio + 5 - 1 := by linarith [Real.one_lt_goldenRatio]
  rw [millin_tail_phi 3 (by decide), h6, div_eq_iff hn.ne', Real.goldenRatio]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  nlinarith only [hs]

theorem millin_complete :
    (∑' j : ℕ, 1 / (Nat.fib (2^j) : ℝ)) = (7 - Real.sqrt 5) / 2 := by
  have h : Summable (fun j : ℕ => 1 / (Nat.fib (2^j) : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    simpa only [one_mul] using (millin_tail 1 Nat.one_pos).summable
  rw [h.tsum_eq_zero_add, pow_zero, Nat.fib_one, Nat.cast_one, millin_one]
  ring

theorem millin_union :
    (∑' j : ℕ, 1 / (Nat.fib (2^(j+1)) : ℝ)) + 1 / (2:ℝ) +
      (∑' j : ℕ, 1 / (Nat.fib (3 * 2^(j+1)) : ℝ)) = 17 / 4 - Real.sqrt 5 := by
  rw [millin_one, millin_three]
  ring

end Star
