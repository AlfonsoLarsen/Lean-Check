module
public import PolySeam.Threshold
public import PolySeam.Phase
public import PolySeam.Model

@[expose] public section

/-! # The two-scale growth model of an actual polynomial calendar -/

noncomputable section
namespace PolySeam
open Filter Topology

private theorem calendarIntLimit {f : ℤ → ℝ} {l : Filter ℝ}
    (h : Tendsto (fun n : ℕ => f n) atTop l) : Tendsto f atTop l := by
  have hto : Tendsto Int.toNat atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [eventually_ge_atTop (k : ℤ)] with n hn
    omega
  refine (h.comp hto).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with n hn
  exact congrArg f (Int.toNat_of_nonneg hn)

private theorem calendarAffineLimit {s : ℝ} (hs : 1 < s) (u v : ℝ) :
    Tendsto (fun n : ℕ => (u * n + v) / s ^ n) atTop (𝓝 0) := by
  have h1 := (tendsto_pow_const_div_const_pow_of_one_lt 1 hs).const_mul u
  have h0 := (tendsto_pow_const_div_const_pow_of_one_lt 0 hs).const_mul v
  simpa only [pow_one, pow_zero, ← mul_div_assoc, mul_one, ← add_div, mul_zero, zero_add]
    using h1.add h0

/-- Width truncation occurs only in a finite prefix for a fixed displacement. -/
theorem widthAt_eventually_cast {d : ℕ} (hd : 0 < d) (k : ℤ) :
    ∀ᶠ n : ℕ in atTop, (widthAt d k n : ℤ) = (d : ℤ) * n + k := by
  filter_upwards [eventually_ge_atTop (-k).toNat] with n hn
  have hdn : (n : ℤ) ≤ (d : ℤ) * n := by exact_mod_cast Nat.le_mul_of_pos_left n hd
  exact Int.toNat_of_nonneg (by omega)

variable {d b : ℕ} {α c s C : ℝ}

theorem calendarLead_small (hd : 0 < d) (hα : 0 < α) (hs : 1 < s)
    (hαd : α ^ d = 1 / c) (hsd : s ^ d = (b : ℝ)) :
    Tendsto (lead b d c) atBot (𝓝 0) := by
  apply tendsto_comp_neg_atTop_iff.mp
  apply calendarIntLimit
  have hl := calendarAffineLimit hs 0 ((d : ℝ) * α)
  refine hl.congr fun n => ?_
  rw [lead_eq_roots hd hα (zero_lt_one.trans hs) hαd hsd, zpow_neg, zpow_natCast]
  ring

theorem calendarLead_large (hd : 0 < d) (hα : 0 < α) (hs : 1 < s)
    (hαd : α ^ d = 1 / c) (hsd : s ^ d = (b : ℝ)) :
    Tendsto (lead b d c) atTop atTop := by
  apply calendarIntLimit
  have hl := ((tendsto_pow_atTop_atTop_of_one_lt hs).const_mul_atTop hα).const_mul_atTop
    (Nat.cast_pos.mpr hd : (0 : ℝ) < d)
  refine hl.congr fun n => ?_
  rw [lead_eq_roots hd hα (zero_lt_one.trans hs) hαd hsd, zpow_natCast]

theorem calendarSecond_small (hd : 0 < d) (hα : 0 < α) (hs : 1 < s)
    (hαd : α ^ d = 1 / c) (hsd : s ^ d = (b : ℝ)) :
    Tendsto (second b d c) atBot (𝓝 0) := by
  apply tendsto_comp_neg_atTop_iff.mp
  apply calendarIntLimit
  have hl := calendarAffineLimit hs (-α) (-α / (s - 1))
  refine hl.congr fun n => ?_
  rw [second_eq_roots hd hα (zero_lt_one.trans hs) hαd hsd, zpow_neg, zpow_natCast,
    Int.cast_neg, Int.cast_natCast]
  ring

/-- The affine remainder divided by the second scale tends to zero. -/
theorem calendarPosition_asymp {A : ℕ → ℕ}
    (hA : Monotone A) (hd : 0 < d) (hb : 1 < b)
    (hα : 0 < α) (hs : 1 < s) (hαd : α ^ d = 1 / c) (hsd : s ^ d = (b : ℝ))
    (hApprox : ∀ n, |(A n : ℝ) - α * s ^ n| ≤ C) (k : ℤ) :
    Tendsto (fun n => ((calendarPosition A (widthAt d k n) : ℝ) -
      lead b d c k * radixScale b n) / (b : ℝ) ^ n) atTop (𝓝 (second b d c k)) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hzero := calendarAffineLimit hb' (2 * C * d) (2 * C * |(k : ℝ)| + |α / (s - 1)|)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
  filter_upwards [widthAt_eventually_cast hd k] with n hn
  have hpow := pow_pos (zero_lt_one.trans hb') n
  rw [Real.norm_eq_abs, div_sub' hpow.ne', abs_div, abs_of_pos hpow,
    lead_eq_roots hd hα (zero_lt_one.trans hs) hαd hsd,
    second_eq_roots hd hα (zero_lt_one.trans hs) hαd hsd, radixScale]
  apply div_le_div_of_nonneg_right _ hpow.le
  have hest := calendarPosition_two_terms hA hs hApprox hsd n (widthAt d k n) k hn
  convert hest using 1 <;> ring_nf

/-- Construct a growth datum directly from the uniform threshold estimate. -/
def growthOfCalendar (A : ℕ → ℕ) (hA : Monotone A) (hd : 0 < d) (hb : 1 < b)
    (hc : 0 < c) (hα : 0 < α) (hs : 1 < s) (hαd : α ^ d = 1 / c) (hsd : s ^ d = (b : ℝ))
    (hApprox : ∀ n, |(A n : ℝ) - α * s ^ n| ≤ C) : Growth b where
  d := d
  hd := hd
  len := calendarPosition A
  mono := calendarPosition_mono A
  w := lead b d c
  m := second b d c
  pos := lead_pos (Nat.cast_pos.mpr (Nat.zero_lt_one.trans hb)) hd hc
  small := calendarLead_small hd hα hs hαd hsd
  large := calendarLead_large hd hα hs hαd hsd
  small₂ := calendarSecond_small hd hα hs hαd hsd
  asymp := calendarPosition_asymp hA hd hb hα hs hαd hsd hApprox

/-- A rational polynomial of positive degree and positive leading coefficient
supplies all the growth data, without any additional asymptotic hypotheses. -/
def polynomialGrowth (P : Polynomial ℚ) (hd : 0 < P.natDegree) (hc : 0 < P.leadingCoeff)
    {b : ℕ} (hb : 1 < b) : Growth b :=
  growthOfCalendar (polynomialThreshold P hd hc hb) (polynomialThreshold_mono P hd hc hb)
    hd hb (by exact_mod_cast hc : (0 : ℝ) < P.leadingCoeff)
    (thresholdAlpha_pos P hc) (calendarRoot_gt_one hd hb)
    (calendarRoot_pow_degree hd
      (one_div_pos.mpr (by exact_mod_cast hc : (0 : ℝ) < P.leadingCoeff)).le)
    (calendarRoot_pow_degree hd (Nat.cast_nonneg b)) (polynomialThreshold_error P hd hc hb)

end PolySeam
end

#print axioms PolySeam.calendarPosition_asymp
#print axioms PolySeam.polynomialGrowth
