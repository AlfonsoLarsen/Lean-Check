module
public import PolySeam.PolynomialGrowth

@[expose] public section

/-!
# Explicit calendar estimates

The integer bounds use the input degree, radix and rational coefficients only.
The width can be zero and the displacement can be negative.
-/

namespace PolySeam

open Finset

/-- Executable rational threshold bound from the coefficients below degree `d`. -/
def thresholdEstimate (d : ℕ) (c : ℚ) (a : ℕ → ℚ) : ℚ :=
  (∑ j ∈ range d, |a j|) / c + 1

/-- A computable constant requiring no operations on algebraic real numbers. -/
def calendarEstimate (d b : ℕ) (c : ℚ) (a : ℕ → ℚ) : ℕ :=
  ⌈2 * thresholdEstimate d c a + (1 + 1 / c) * d * b⌉₊

/-- The calendar bound evaluated on a rational polynomial. -/
def calendarConstant (P : Polynomial ℚ) (b : ℕ) : ℕ :=
  calendarEstimate P.natDegree b P.leadingCoeff P.coeff

theorem thresholdEstimate_cast (P : Polynomial ℚ) :
    (thresholdEstimate P.natDegree P.leadingCoeff P.coeff : ℝ) = thresholdBound P := by
  simp only [thresholdEstimate, thresholdBound, calendarCoeffSum, calendarRealPolynomial,
    Polynomial.natDegree_map, Polynomial.coeff_map, Rat.cast_add, Rat.cast_one, Rat.cast_div,
    Rat.cast_sum, Rat.cast_abs, Rat.coe_castHom]

theorem calendarConstant_spec (P : Polynomial ℚ) (b : ℕ) :
    2 * thresholdBound P + (1 + 1 / (P.leadingCoeff : ℝ)) * P.natDegree * b ≤
      (calendarConstant P b : ℝ) := by
  let c := P.leadingCoeff
  have h := Nat.le_ceil (2 * thresholdEstimate P.natDegree c P.coeff +
    (1 + 1 / c) * P.natDegree * b)
  have h' := (Rat.cast_le (K := ℝ)).mpr h
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_div, Rat.cast_one, c,
    Rat.cast_natCast, thresholdEstimate_cast] at h'
  exact h'

theorem thresholdAlpha_le (P : Polynomial ℚ) (hd : 0 < P.natDegree) (hc : 0 < P.leadingCoeff) :
    thresholdAlpha P ≤ 1 + 1 / (P.leadingCoeff : ℝ) := by
  have hc' : (0 : ℝ) < P.leadingCoeff := by exact_mod_cast hc
  have hw : thresholdAlpha P ^ P.natDegree = 1 / (P.leadingCoeff : ℝ) :=
    calendarRoot_pow_degree hd (one_div_pos.mpr hc').le
  rcases le_total (thresholdAlpha P) 1 with h | h
  · exact h.trans (le_add_of_nonneg_right (one_div_pos.mpr hc').le)
  · rw [← hw]
    exact (le_self_pow₀ h hd.ne').trans (le_add_of_nonneg_left zero_le_one)

/-- The reciprocal spacing of a radix root is bounded by a rational integer. -/
theorem calendarSpacing_le {b d : ℕ} {s : ℝ} (hb : 1 < b) (hs : 1 < s)
    (hsd : s ^ d = (b : ℝ)) : 1 / (s - 1) ≤ (d : ℝ) * b := by
  have hsum : (∑ j ∈ range d, s ^ j) ≤ (d : ℝ) * b := by
    rw [← hsd]
    simpa only [card_range, nsmul_eq_mul] using sum_le_card_nsmul (range d) (fun j => s ^ j)
      (s ^ d) (fun j hj => pow_le_pow_right₀ hs.le (mem_range.mp hj).le)
  refine le_trans ((div_le_iff₀ (sub_pos.mpr hs)).mpr ?_) hsum
  rw [geom_sum_mul, hsd]
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  linarith

theorem polynomialGrowth_error (P : Polynomial ℚ) (hd : 0 < P.natDegree)
    (hc : 0 < P.leadingCoeff) {b : ℕ} (hb : 1 < b)
    (n h : ℕ) (k : ℤ) (hidx : (h : ℤ) = (P.natDegree : ℤ) * n + k) :
    |((polynomialGrowth P hd hc hb).len h : ℝ) -
      (lead b P.natDegree P.leadingCoeff k * radixScale b n +
      second b P.natDegree P.leadingCoeff k * (b : ℝ)^n)| ≤
      (calendarConstant P b : ℝ) * ((h : ℝ) + 1) := by
  let s := calendarRoot P.natDegree (b : ℝ)
  let α := thresholdAlpha P
  have hs : 1 < s := calendarRoot_gt_one hd hb
  have hsd : s ^ P.natDegree = (b : ℝ) := calendarRoot_pow_degree hd (Nat.cast_nonneg b)
  have hc' : (0 : ℝ) < P.leadingCoeff := by exact_mod_cast hc
  have hα : 0 < α := thresholdAlpha_pos P hc
  have hαd : α ^ P.natDegree = 1 / (P.leadingCoeff : ℝ) :=
    calendarRoot_pow_degree hd (one_div_pos.mpr hc').le
  have he := calendarPosition_error (polynomialThreshold_mono P hd hc hb) hs
    (polynomialThreshold_error P hd hc hb) h
  rw [calendarModel_shift hs hsd hidx] at he
  rw [lead_eq_roots hd hα (zero_lt_one.trans hs) hαd hsd,
      second_eq_roots hd hα (zero_lt_one.trans hs) hαd hsd, radixScale]
  rw [mul_assoc (P.natDegree : ℝ) α (s ^ k), mul_comm (α * s ^ k)] at he
  have ha : |α / (s - 1)| ≤ (1 + 1 / (P.leadingCoeff : ℝ)) * P.natDegree * b := by
    rw [abs_of_pos (div_pos hα (sub_pos.mpr hs)), ← mul_one_div, mul_assoc]
    exact mul_le_mul (thresholdAlpha_le P hd hc) (calendarSpacing_le hb hs hsd)
      (one_div_pos.mpr (sub_pos.mpr hs)).le (by positivity)
  refine he.trans ?_
  have hC := calendarConstant_spec P b
  have hB := thresholdBound_pos P hc
  have h1 : 2 * thresholdBound P ≤ (calendarConstant P b : ℝ) :=
    (le_add_of_nonneg_right (by positivity)).trans hC
  have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg h : (0 : ℝ) ≤ h)
  unfold α at ha
  linarith only [ha, hC, hB, h2]


/-! ## Elementary bounds for signed offsets -/

/-- A common bound for both coefficients over the whole half-line `k ≤ R`. -/
def phaseMax (B R : ℕ) : ℕ := B * (R + 2 * B^2) * B^R

/-- A common cutoff on both sides, polynomial in the reciprocal tolerance. -/
def phaseRadius (B L : ℕ) : ℕ := 6 * B^5 * L

variable {b d B : ℕ} {c : ℝ}

private theorem phaseData (hb : 1 < b) (hd : 0 < d) (hc : 0 < c)
    (hbB : b ≤ B) (hdB : d ≤ B) (hcB : c ≤ B) (hiB : 1 / c ≤ B) :
    ∃ s α : ℝ, 1 < s ∧ s ^ d = (b : ℝ) ∧ 0 < α ∧ α ^ d = 1 / c ∧
      α ≤ B ∧ 1 ≤ α * B ∧ 1 / (s - 1) ≤ (B : ℝ)^2 := by
  let s := calendarRoot d (b : ℝ)
  let α := calendarRoot d (1 / c)
  have hs : 1 < s := calendarRoot_gt_one hd hb
  have hsd : s ^ d = (b : ℝ) := calendarRoot_pow_degree hd (Nat.cast_nonneg _)
  have hα : 0 < α := Real.rpow_pos_of_pos (one_div_pos.mpr hc) _
  have hαd : α ^ d = 1 / c := calendarRoot_pow_degree hd (one_div_pos.mpr hc).le
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hb.le.trans hbB
  refine ⟨s, α, hs, hsd, hα, hαd, ?_, ?_, ?_⟩
  · rcases le_total α 1 with h | h
    · exact h.trans hB1
    exact (le_self_pow₀ h hd.ne').trans (hαd.le.trans hiB)
  · rcases le_total 1 α with h | h
    · simpa using mul_le_mul h hB1 zero_le_one hα.le
    have hpow : α ^ d ≤ α := by simpa using pow_le_pow_of_le_one hα.le h hd
    have hcα : 1 / c ≤ α := hαd.ge.trans hpow
    exact ((div_le_iff₀ hc).mp hcα).trans (mul_le_mul_of_nonneg_left hcB hα.le)
  · rw [pow_two]
    exact (calendarSpacing_le hb hs hsd).trans
      (mul_le_mul (Nat.cast_le.mpr hdB) (Nat.cast_le.mpr hbB) (by positivity) (by positivity))

/-- Bernoulli's inequality controls all inverse powers, including offset zero. -/
private theorem invPowBound {s : ℝ} (hs : 1 < s) (ha : 1 / (s - 1) ≤ (B : ℝ)^2)
    (j : ℕ) : (j : ℝ) ≤ (B : ℝ)^2 * s^j := by
  have h := one_add_mul_le_pow (by linarith : -2 ≤ s - 1) j
  rw [show 1 + (s - 1) = s by ring] at h
  have hj : (j : ℝ) * (s - 1) ≤ s ^ j := by linarith
  have hj' := (le_div_iff₀ (sub_pos.mpr hs)).mpr hj
  rw [← mul_one_div, mul_comm] at hj'
  exact hj'.trans (mul_le_mul_of_nonneg_right ha (pow_nonneg (by linarith) _))

/-- Both primary and secondary terms are uniformly bounded on a half-line.
The lower endpoint is unrestricted, even when it depends on the scale. -/
theorem phase_upper (hb : 1 < b) (hd : 0 < d) (hc : 0 < c)
    (hbB : b ≤ B) (hdB : d ≤ B) (hcB : c ≤ B) (hiB : 1 / c ≤ B)
    (R : ℕ) (k : ℤ) (hk : k ≤ (R : ℤ)) :
    lead b d c k ≤ phaseMax B R ∧ |second b d c k| ≤ phaseMax B R := by
  obtain ⟨s, α, hs, hsd, hα, hαd, hαB, _, ha⟩ := phaseData hb hd hc hbB hdB hcB hiB
  have hs0 := zero_lt_one.trans hs
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast hb.le.trans hbB
  have hsk : s^k ≤ (B : ℝ)^R := by
    have hsB := (le_self_pow₀ hs.le hd.ne').trans (hsd.le.trans (Nat.cast_le.mpr hbB))
    have h := zpow_le_zpow_right₀ hs.le hk
    rw [zpow_natCast] at h
    exact h.trans (pow_le_pow_left₀ hs0.le hsB R)
  have hdR : (d : ℝ) ≤ R + 2 * (B : ℝ)^2 := by
    have h : (d : ℝ) ≤ B := by exact_mod_cast hdB
    nlinarith only [h, hB, Nat.cast_nonneg R (α := ℝ)]
  rw [lead_eq_roots hd hα hs0 hαd hsd, second_eq_roots hd hα hs0 hαd hsd, phaseMax]
  push_cast
  constructor
  · rw [← mul_assoc, mul_comm (d : ℝ)]
    exact mul_le_mul (mul_le_mul hαB hdR (by positivity) (by positivity)) hsk
      (by positivity) (by positivity)
  have habs : |(k : ℝ)| * s^k ≤ (R + (B : ℝ)^2) * (B : ℝ)^R := by
    by_cases hk0 : 0 ≤ k
    · rw [abs_of_nonneg (by exact_mod_cast hk0 : (0 : ℝ) ≤ k)]
      have h : (k : ℝ) ≤ R := by exact_mod_cast hk
      exact mul_le_mul (h.trans (le_add_of_nonneg_right (sq_nonneg _))) hsk
        (by positivity) (by positivity)
    let j := (-k).toNat
    have hj : k = -(j : ℤ) := by unfold j; omega
    rw [hj, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
      zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    have h := (div_le_iff₀ (pow_pos hs0 j)).mpr (invPowBound hs ha j)
    exact h.trans ((le_add_of_nonneg_left (Nat.cast_nonneg R)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB)))
  have hsec : |(k : ℝ) - 1 / (s - 1)| * s^k ≤ (R + 2 * (B : ℝ)^2) * (B : ℝ)^R := by
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (zpow_pos hs0 k).le).trans ?_
    rw [abs_of_pos (one_div_pos.mpr (sub_pos.mpr hs)), add_mul]
    refine (add_le_add habs (mul_le_mul ha hsk (by positivity) (by positivity))).trans ?_
    exact le_of_eq (by ring)
  rw [abs_mul, abs_of_pos (mul_pos hα (zpow_pos hs0 k)), mul_left_comm, mul_assoc (B : ℝ)]
  exact mul_le_mul hαB hsec (by positivity) (by positivity)


/-- Half the truncation radius suffices to make `s^r` dominate the constants.
The remaining half absorbs the extra factor of the offset in the second term. -/
private theorem halfRadius_bound {s : ℝ} (hB : (1 : ℝ) ≤ B) (hs : 1 < s)
    (ha : 1 / (s - 1) ≤ (B : ℝ)^2) (L : ℕ) :
    3 * (B : ℝ)^3 * L ≤ s^(3 * B^5 * L) := by
  refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_one.trans_le hB) 2)
  have h := invPowBound hs ha (3 * B^5 * L)
  push_cast at h
  exact le_trans (le_of_eq (by ring)) h

theorem phase_small (hb : 1 < b) (hd : 0 < d) (hc : 0 < c)
    (hbB : b ≤ B) (hdB : d ≤ B) (hcB : c ≤ B) (hiB : 1 / c ≤ B)
    {L : ℕ} (hL : 1 ≤ L) (k : ℤ) (hk : k < -(phaseRadius B L : ℤ)) :
    lead b d c k ≤ 1 / (L : ℝ) ∧ |second b d c k| ≤ 1 / (L : ℝ) := by
  obtain ⟨s, α, hs, hsd, hα, hαd, hαB, _, ha⟩ := phaseData hb hd hc hbB hdB hcB hiB
  have hs0 := zero_lt_one.trans hs
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast hb.le.trans hbB
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let r := 3 * B^5 * L
  let j := (-k).toNat - r
  have hrad : phaseRadius B L = r + r := by unfold phaseRadius r; ring
  rw [hrad] at hk
  have hj : k = -((j + r : ℕ) : ℤ) := by unfold j; omega
  have hrj : r ≤ j := by unfold j; omega
  have hsj : (1 : ℝ) ≤ s^j := one_le_pow₀ hs.le
  have hsr : 3 * (B : ℝ)^3 * L ≤ s^r := halfRadius_bound hB hs ha L
  have ht : ((j : ℝ) + r + 1 / (s - 1)) ≤ 3 * (B : ℝ)^2 * s^j := by
    have hrj' : (r : ℝ) ≤ j := by exact_mod_cast hrj
    have ha' := ha.trans (le_mul_of_one_le_right (sq_nonneg _) hsj)
    linarith only [hrj', invPowBound hs ha j, ha']
  have hu : (j + (r : ℝ) + 1 / (s - 1)) * α * L ≤ s^(j + r) := by
    rw [pow_add]
    calc
      _ ≤ 3 * (B : ℝ)^2 * s^j * B * L := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul ht hαB hα.le (by positivity)) hL'.le
      _ = s^j * (3 * (B : ℝ)^3 * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsr (pow_pos hs0 _).le
  have hd' : (d : ℝ) * α * L ≤ s^(j + r) := by
    have hdx : (d : ℝ) ≤ B := Nat.cast_le.mpr hdB
    have hB2 : (B : ℝ) * B ≤ 3 * (B : ℝ)^3 := by
      rw [← pow_two]
      exact (pow_le_pow_right₀ hB (show 2 ≤ 3 by decide)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    rw [pow_add]
    exact le_trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul hdx hαB hα.le (by positivity)).trans hB2) hL'.le)
      (hsr.trans (le_mul_of_one_le_left (pow_pos hs0 _).le hsj))
  rw [lead_eq_roots hd hα hs0 hαd hsd, second_eq_roots hd hα hs0 hαd hsd,
    hj, zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast, Nat.cast_add]
  have hneg : -((j : ℝ) + r) - 1 / (s - 1) ≤ 0 :=
    sub_nonpos.mpr ((neg_nonpos.mpr (by positivity)).trans (one_div_pos.mpr (sub_pos.mpr hs)).le)
  rw [abs_mul, abs_of_nonpos hneg, neg_sub, sub_neg_eq_add, add_comm (1 / (s - 1)),
    abs_of_pos (mul_pos hα (inv_pos.mpr (pow_pos hs0 _))), ← mul_assoc, ← mul_assoc,
    ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hs0 _) hL',
    div_le_div_iff₀ (pow_pos hs0 _) hL', one_mul]
  exact ⟨hd', hu⟩

theorem phase_large (hb : 1 < b) (hd : 0 < d) (hc : 0 < c)
    (hbB : b ≤ B) (hdB : d ≤ B) (hcB : c ≤ B) (hiB : 1 / c ≤ B)
    {L : ℕ} (hL : 1 ≤ L) (k : ℤ) (hk : (phaseRadius B L : ℤ) < k) :
    (L : ℝ) < lead b d c k := by
  obtain ⟨s, α, hs, hsd, hα, hαd, _, hBα, ha⟩ := phaseData hb hd hc hbB hdB hcB hiB
  have hs0 := zero_lt_one.trans hs
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast hb.le.trans hbB
  have hL' : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hrad : 3 * B^5 * L ≤ phaseRadius B L := by
    unfold phaseRadius
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have hrad' : ((3 * B^5 * L : ℕ) : ℤ) ≤ k := (Int.ofNat_le.mpr hrad).trans hk.le
  have hsk := zpow_le_zpow_right₀ hs.le hrad'
  rw [zpow_natCast] at hsk
  have hB3 : (B : ℝ) < 3 * (B : ℝ)^3 :=
    lt_of_le_of_lt (le_self_pow₀ hB (show (3 : ℕ) ≠ 0 by decide))
      (lt_mul_of_one_lt_left (pow_pos (zero_lt_one.trans_le hB) _) (by norm_num))
  have hu : (B : ℝ) * L < s^k :=
    (mul_lt_mul_of_pos_right hB3 hL').trans_le ((halfRadius_bound hB hs ha L).trans hsk)
  rw [lead_eq_roots hd hα hs0 hαd hsd]
  calc
    _ ≤ α * B * L := le_mul_of_one_le_left hL'.le hBα
    _ = α * (B * (L : ℝ)) := mul_assoc _ _ _
    _ < α * s^k := mul_lt_mul_of_pos_left hu hα
    _ ≤ _ := le_mul_of_one_le_left (mul_pos hα (zpow_pos hs0 _)).le hd'

end PolySeam

#print axioms PolySeam.polynomialGrowth_error
#print axioms PolySeam.phase_upper
#print axioms PolySeam.phase_small
#print axioms PolySeam.phase_large
