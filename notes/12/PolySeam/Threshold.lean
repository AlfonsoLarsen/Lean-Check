module
public import PolySeam.Calendar

@[expose] public section

/-! # Thresholds for rational polynomials at an integer radix -/

noncomputable section
namespace PolySeam

def calendarRealPolynomial (P : Polynomial ℚ) : Polynomial ℝ :=
  P.map (Rat.castHom ℝ)

theorem calendarRealPolynomial_degree (P : Polynomial ℚ) (hd : 0 < P.natDegree) :
    (calendarRealPolynomial P).natDegree = P.natDegree - 1 + 1 := by
  rw [calendarRealPolynomial, Polynomial.natDegree_map]
  omega

theorem calendarRealPolynomial_lc (P : Polynomial ℚ) :
    (calendarRealPolynomial P).leadingCoeff = (P.leadingCoeff : ℝ) :=
  Polynomial.leadingCoeff_map (Rat.castHom ℝ)

theorem calendarRealPolynomial_pos (P : Polynomial ℚ) (hc : 0 < P.leadingCoeff) :
    0 < (calendarRealPolynomial P).leadingCoeff := by
  rw [calendarRealPolynomial_lc]
  exact_mod_cast hc

theorem calendarRealPolynomial_eval (P : Polynomial ℚ) (n : ℕ) :
    (calendarRealPolynomial P).eval (n : ℝ) = ((P.eval (n : ℚ) : ℚ) : ℝ) := by
  have he := Polynomial.eval_map_apply (p := P) (Rat.castHom ℝ) (n : ℚ)
  change (calendarRealPolynomial P).eval ((n : ℚ) : ℝ) = ((P.eval (n : ℚ) : ℚ) : ℝ) at he
  simpa only [Rat.cast_natCast] using he

variable (P : Polynomial ℚ) (hd : 0 < P.natDegree) (hc : 0 < P.leadingCoeff)
    {b : ℕ} (hb : 1 < b)

/-- First positive index at which the polynomial reaches the radix threshold. -/
def polynomialThreshold (_hb : 1 < b) : ℕ → ℕ :=
  polynomialCalendar (calendarRealPolynomial_degree P hd) (calendarRealPolynomial_pos P hc) (b : ℝ)

theorem polynomialThreshold_mono : Monotone (polynomialThreshold P hd hc hb) :=
  polynomialCalendar_mono _ _ (by exact_mod_cast hb.le)

theorem polynomialThreshold_pos (h : ℕ) : 0 < polynomialThreshold P hd hc hb h :=
  (polynomialCalendar_spec (calendarRealPolynomial_degree P hd)
    (calendarRealPolynomial_pos P hc) (b : ℝ) h).1

theorem polynomialThreshold_zero (h1 : 1 ≤ P.eval 1) : polynomialThreshold P hd hc hb 0 = 1 := by
  apply polynomialCalendar_zero
  have hx := calendarRealPolynomial_eval P 1
  simp only [Nat.cast_one] at hx
  rw [hx]
  exact_mod_cast h1

theorem polynomialThreshold_spec (h : ℕ) :
    (b : ℚ) ^ h ≤ P.eval (polynomialThreshold P hd hc hb h : ℚ) := by
  have hi := (polynomialCalendar_spec (calendarRealPolynomial_degree P hd)
    (calendarRealPolynomial_pos P hc) (b : ℝ) h).2
  rw [calendarRealPolynomial_eval] at hi
  unfold polynomialThreshold
  exact_mod_cast hi

theorem polynomialThreshold_min (h n : ℕ) (hn : 0 < n) (hlt : n < polynomialThreshold P hd hc hb h) :
    P.eval (n : ℚ) < (b : ℚ) ^ h := by
  by_contra! hge
  apply Nat.find_min (calendarThreshold_exists (calendarRealPolynomial_degree P hd)
    (calendarRealPolynomial_pos P hc) ((b : ℝ) ^ h)) hlt
  refine ⟨hn, ?_⟩
  rw [calendarRealPolynomial_eval]
  exact_mod_cast hge

/-- Multiplicative factor in the model for the first index. -/
def thresholdAlpha : ℝ := calendarRoot P.natDegree (1 / (P.leadingCoeff : ℝ))

/-- Explicit additive error for the threshold model. -/
def thresholdBound : ℝ :=
  calendarCoeffSum (calendarRealPolynomial P) / (P.leadingCoeff : ℝ) + 1

theorem thresholdAlpha_pos (hc' : 0 < P.leadingCoeff) : 0 < thresholdAlpha P :=
  Real.rpow_pos_of_pos (one_div_pos.mpr (by exact_mod_cast hc')) _

theorem thresholdBound_pos (hc' : 0 < P.leadingCoeff) : 0 < thresholdBound P := by
  have hc0 : (0 : ℝ) < P.leadingCoeff := by exact_mod_cast hc'
  exact add_pos_of_nonneg_of_pos
    (div_nonneg (calendarCoeffSum_nonneg _) hc0.le) zero_lt_one

theorem calendarRoot_pow_degree {d : ℕ} (hd' : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    calendarRoot d x ^ d = x :=
  Real.rpow_inv_natCast_pow hx hd'.ne'

theorem calendarRoot_gt_one {d b : ℕ} (hd' : 0 < d) (hb' : 1 < b) :
    1 < calendarRoot d (b : ℝ) :=
  Real.one_lt_rpow (by exact_mod_cast hb') (inv_pos.mpr (Nat.cast_pos.mpr hd'))

theorem polynomialThreshold_error (h : ℕ) :
    |(polynomialThreshold P hd hc hb h : ℝ) -
      thresholdAlpha P * calendarRoot P.natDegree (b : ℝ) ^ h| ≤ thresholdBound P := by
  have hn : P.natDegree - 1 + 1 = P.natDegree := by omega
  have ha : thresholdAlpha P ^ (P.natDegree - 1 + 1) =
      1 / (calendarRealPolynomial P).leadingCoeff := by
    rw [hn, calendarRealPolynomial_lc]
    apply calendarRoot_pow_degree hd
    exact (one_div_pos.mpr (by exact_mod_cast hc : (0 : ℝ) < P.leadingCoeff)).le
  have hs : calendarRoot P.natDegree (b : ℝ) ^ (P.natDegree - 1 + 1) = (b : ℝ) := by
    rw [hn]
    exact calendarRoot_pow_degree hd (Nat.cast_nonneg b)
  have he := polynomialCalendar_error (calendarRealPolynomial_degree P hd)
    (calendarRealPolynomial_pos P hc) (thresholdAlpha_pos P hc) ha (calendarRoot_gt_one hd hb) hs h
  rw [calendarRealPolynomial_lc] at he
  exact he

/-- The estimated position of the threshold also bounds the size of all
values needed to form the finite differences of the polynomial. -/
theorem polynomialThreshold_upper :
    ∃ D : ℝ, 0 < D ∧ ∀ h, ((polynomialThreshold P hd hc hb h : ℝ) +
      (P.natDegree : ℝ)) ^ P.natDegree ≤ D * (b : ℝ) ^ h := by
  let s := calendarRoot P.natDegree (b : ℝ)
  let R := thresholdAlpha P + thresholdBound P + (P.natDegree : ℝ)
  have ha := thresholdAlpha_pos P hc
  have hc0 := thresholdBound_pos P hc
  have hs : 1 < s := calendarRoot_gt_one hd hb
  have hR : 0 < R := add_pos_of_pos_of_nonneg (add_pos ha hc0) (Nat.cast_nonneg _)
  refine ⟨R ^ P.natDegree, pow_pos hR _, fun h => ?_⟩
  have hin := (abs_sub_le_iff.mp (polynomialThreshold_error P hd hc hb h)).1
  have hmul := le_mul_of_one_le_right (add_nonneg hc0.le (Nat.cast_nonneg P.natDegree))
    (one_le_pow₀ (n := h) hs.le)
  have hA : (polynomialThreshold P hd hc hb h : ℝ) + (P.natDegree : ℝ) ≤ R * s ^ h := by
    unfold R
    unfold s at hmul ⊢
    linarith only [hmul, hin]
  have hsD : s ^ P.natDegree = (b : ℝ) := calendarRoot_pow_degree hd (Nat.cast_nonneg b)
  calc
    _ ≤ (R * s ^ h) ^ P.natDegree := pow_le_pow_left₀ (by positivity) hA _
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm h, pow_mul, hsD]

end PolySeam
end

#print axioms PolySeam.polynomialThreshold_error
#print axioms PolySeam.polynomialThreshold_upper
