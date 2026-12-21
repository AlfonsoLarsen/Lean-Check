module
public import Mathlib

@[expose] public section

open Filter Topology

namespace Jose

/-- A fixed forward shift has the corresponding limiting ratio. -/
theorem shiftRatio {a : ℕ → ℕ} {r : ℝ} (hm : StrictMono a)
    (ht : Tendsto (fun k => (a (k+1) : ℝ) / a k) atTop (𝓝 r)) (t : ℕ) :
    Tendsto (fun k => (a (k+t) : ℝ) / a k) atTop (𝓝 (r ^ t)) := by
  induction t with
  | zero =>
    rw [pow_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hm.tendsto_atTop.eventually (eventually_gt_atTop 0)] with k hk
    simpa only [Nat.add_zero] using (div_self (Nat.cast_ne_zero (R := ℝ) |>.mpr hk.ne')).symm
  | succ t ih =>
    rw [pow_succ']
    refine ((ht.comp (tendsto_add_atTop_nat t)).mul ih).congr' ?_
    filter_upwards [hm.tendsto_atTop.eventually (eventually_gt_atTop 0)] with k hk
    have h : 0 < a (k+t) := hk.trans_le (hm.monotone (Nat.le_add_right k t))
    simp only [Function.comp_apply, ← Nat.add_assoc]
    exact div_mul_div_cancel₀ (Nat.cast_pos (α := ℝ) |>.mpr h).ne'

end Jose
