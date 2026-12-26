module
public import PolySeam.Base

@[expose] public section

/-!
# The first two terms of a block calendar

`A h` is the first index whose value has more than `h` digits, with `A 0 = 1`.
Equal consecutive thresholds are allowed. The estimates here take an explicit
uniform threshold approximation as input. No polynomial inverse is assumed exact.
-/

namespace PolySeam

open Finset

/-- Number of digits in the first `h` blocks, including empty blocks. -/
def calendarPosition (A : ℕ → ℕ) (h : ℕ) : ℕ :=
  ∑ j ∈ range h, (j + 1) * (A (j + 1) - A j)

theorem calendarPosition_succ (A : ℕ → ℕ) (h : ℕ) :
    calendarPosition A (h + 1) = calendarPosition A h + (h + 1) * (A (h + 1) - A h) :=
  sum_range_succ _ h

theorem calendarPosition_mono (A : ℕ → ℕ) : Monotone (calendarPosition A) := by
  apply monotone_nat_of_le_succ
  intro h
  rw [calendarPosition_succ]
  exact Nat.le_add_right _ _

/-- Relate the block convention to the sum of individual digit lengths. -/
theorem calendarPosition_eq_sum_lengths {A L : ℕ → ℕ}
    (hA : Monotone A) (h0 : A 0 = 1)
    (hL : ∀ j n, A j ≤ n → n < A (j + 1) → L n = j + 1) (h : ℕ) :
    calendarPosition A h = ∑ n ∈ Ico 1 (A h), L n := by
  induction h with
  | zero => simp [calendarPosition, h0]
  | succ h ih =>
    have hstart : 1 ≤ A h := h0 ▸ hA (Nat.zero_le h)
    have hrow : (∑ n ∈ Ico (A h) (A (h + 1)), L n) =
        (h + 1) * (A (h + 1) - A h) := by
      calc
        _ = ∑ _n ∈ Ico (A h) (A (h + 1)), (h + 1) := by
          refine sum_congr rfl fun n hn => ?_
          exact hL h n (mem_Ico.mp hn).1 (mem_Ico.mp hn).2
        _ = _ := by simp [Nat.mul_comm]
    rw [calendarPosition_succ, ih, ← hrow, sum_Ico_consecutive L hstart (hA (Nat.le_succ h))]

/-- Abel summation over the thresholds. Index zero accounts for the initial 1. -/
theorem calendarPosition_cast {A : ℕ → ℕ} (hA : Monotone A) (h : ℕ) :
    (calendarPosition A h : ℝ) = (h : ℝ) * A h - ∑ j ∈ range h, (A j : ℝ) := by
  induction h with
  | zero => simp [calendarPosition]
  | succ h ih =>
    rw [calendarPosition_succ, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (hA (Nat.le_succ h)), ih, sum_range_succ]
    push_cast
    ring

/-- Formula (1) with the initial threshold displayed separately. -/
theorem calendarPosition_eq {A : ℕ → ℕ} (hA : Monotone A) (h0 : A 0 = 1) (n : ℕ) :
    (calendarPosition A (n + 1) : ℝ) =
      ((n : ℝ) + 1) * (A (n + 1) : ℝ) - (∑ j ∈ range n, (A (j + 1) : ℝ)) - 1 := by
  rw [calendarPosition_cast hA, sum_range_succ', h0]
  push_cast
  ring

private theorem calendarGeometricSum {s : ℝ} (hs : 1 < s) (α : ℝ) (h : ℕ) :
    (∑ j ∈ range h, α * s ^ j) = α * (s ^ h - 1) / (s - 1) := by
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs)
  induction h with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    field_simp
    ring

private theorem calendarErrorSum {A : ℕ → ℕ} {α s C : ℝ}
    (hApprox : ∀ n, |(A n : ℝ) - α * s ^ n| ≤ C) (h : ℕ) :
    |∑ j ∈ range h, ((A j : ℝ) - α * s ^ j)| ≤ (h : ℝ) * C := by
  induction h with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    exact (abs_add_le _ _).trans (add_le_add ih (hApprox n))

/-- Explicit linear remainder for the two-term position estimate at any width. -/
theorem calendarPosition_error {A : ℕ → ℕ} {α s C : ℝ}
    (hA : Monotone A) (hs : 1 < s)
    (hApprox : ∀ n, |(A n : ℝ) - α * s ^ n| ≤ C) (h : ℕ) :
    |(calendarPosition A h : ℝ) - α * ((h : ℝ) - 1 / (s - 1)) * s ^ h| ≤
      2 * C * h + |α / (s - 1)| := by
  have hid : (calendarPosition A h : ℝ) - α * ((h : ℝ) - 1 / (s - 1)) * s ^ h =
      (h : ℝ) * ((A h : ℝ) - α * s ^ h) -
        (∑ j ∈ range h, ((A j : ℝ) - α * s ^ j)) + α / (s - 1) := by
    rw [calendarPosition_cast hA, sum_sub_distrib, calendarGeometricSum hs]
    ring
  have hf : |(h : ℝ) * ((A h : ℝ) - α * s ^ h)| ≤ (h : ℝ) * C := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg h)]
    exact mul_le_mul_of_nonneg_left (hApprox h) (Nat.cast_nonneg h)
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [sub_eq_add_neg, show 2 * C * (h : ℝ) = h * C + h * C by ring]
  refine (abs_add_le _ _).trans (add_le_add hf ?_)
  rw [abs_neg]
  exact calendarErrorSum hApprox h

/-- The exact geometric model at a signed shift. The index equation ensures
that a negative shift never causes truncated subtraction in the calendar. -/
theorem calendarModel_shift {α s b : ℝ} {d N h : ℕ} {k : ℤ} (hs : 1 < s)
    (hb : s ^ d = b) (hidx : (h : ℤ) = (d : ℤ) * N + k) :
    α * ((h : ℝ) - 1 / (s - 1)) * s ^ h =
      ((d : ℝ) * α * s ^ k) * ((N : ℝ) * b ^ N) +
      (α * s ^ k * ((k : ℝ) - 1 / (s - 1))) * b ^ N := by
  have hidx' : (h : ℤ) = ((d * N : ℕ) : ℤ) + k := by simpa using hidx
  have hpow : s ^ h = b ^ N * s ^ k := by
    have hs0 : s ≠ 0 := ne_of_gt (lt_trans zero_lt_one hs)
    rw [← zpow_natCast s h, hidx', zpow_add₀ hs0, zpow_natCast, pow_mul, hb]
  have hr := congrArg (fun t : ℤ => (t : ℝ)) hidx
  push_cast at hr
  rw [hr, hpow]
  ring

/-- Formula (3). The remainder is explicitly affine in `N` for fixed `k : ℤ`. -/
theorem calendarPosition_two_terms {A : ℕ → ℕ} {α s C b : ℝ} {d : ℕ}
    (hA : Monotone A) (hs : 1 < s) (hApprox : ∀ n, |(A n : ℝ) - α * s ^ n| ≤ C)
    (hb : s ^ d = b) (N h : ℕ) (k : ℤ) (hidx : (h : ℤ) = (d : ℤ) * N + k) :
    |(calendarPosition A h : ℝ) -
      (((d : ℝ) * α * s ^ k) * ((N : ℝ) * b ^ N) +
        (α * s ^ k * ((k : ℝ) - 1 / (s - 1))) * b ^ N)| ≤
      2 * C * ((d : ℝ) * N + |(k : ℝ)|) + |α / (s - 1)| := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hApprox 0)
  have hr := congrArg (fun t : ℤ => (t : ℝ)) hidx
  push_cast at hr
  have hh : (h : ℝ) ≤ (d : ℝ) * N + |(k : ℝ)| := by
    rw [hr]
    exact add_le_add le_rfl (le_abs_self _)
  rw [← calendarModel_shift hs hb hidx]
  refine (calendarPosition_error hA hs hApprox h).trans (add_le_add ?_ le_rfl)
  exact mul_le_mul_of_nonneg_left hh (mul_nonneg zero_le_two hc)

/-- Version with an approximation only above width zero and the initial
threshold given by the digit convention. -/
theorem calendarPosition_two_terms_pos {A : ℕ → ℕ} {α s C b : ℝ} {d : ℕ}
    (hA : Monotone A) (h0 : A 0 = 1) (hs : 1 < s)
    (hApprox : ∀ n, 0 < n → |(A n : ℝ) - α * s ^ n| ≤ C)
    (hb : s ^ d = b) (N h : ℕ) (k : ℤ) (hidx : (h : ℤ) = (d : ℤ) * N + k) :
    |(calendarPosition A h : ℝ) -
      (((d : ℝ) * α * s ^ k) * ((N : ℝ) * b ^ N) +
        (α * s ^ k * ((k : ℝ) - 1 / (s - 1))) * b ^ N)| ≤
      2 * max C |1 - α| * ((d : ℝ) * N + |(k : ℝ)|) + |α / (s - 1)| := by
  refine calendarPosition_two_terms hA hs ?_ hb N h k hidx
  rintro (_ | n)
  · simp [h0]
  · exact (hApprox _ (Nat.succ_pos n)).trans (le_max_left _ _)

/-- The algebraic characterization of the positive root in the leading term. -/
theorem calendarRoot_pow {α c s b : ℝ} {d : ℕ}
    (hc : α ^ d = 1 / c) (hb : s ^ d = b) (k : ℤ) :
    (α * s ^ k) ^ d = b ^ k / c := by
  rw [mul_pow, hc, ← zpow_natCast (s ^ k) d, zpow_comm, zpow_natCast, hb]
  ring

/-! ## Polynomial thresholds

The proof uses the value at the crossing and, if the crossing is after index
one, the value immediately before it. It does not require monotonicity of the
polynomial on the real line.
-/

noncomputable section

/-- The sum of absolute values of all coefficients below the leading one. -/
def calendarCoeffSum (P : Polynomial ℝ) : ℝ :=
  ∑ j ∈ range P.natDegree, |P.coeff j|

theorem calendarCoeffSum_nonneg (P : Polynomial ℝ) : 0 ≤ calendarCoeffSum P :=
  sum_nonneg (fun _ _ => abs_nonneg _)

theorem calendarPolynomial_error {P : Polynomial ℝ} {d : ℕ}
    (hd : P.natDegree = d + 1) {n : ℕ} (hn : 0 < n) :
    |P.eval (n : ℝ) - P.leadingCoeff * (n : ℝ) ^ (d + 1)| ≤
      calendarCoeffSum P * (n : ℝ) ^ d := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Polynomial.eval_eq_sum_range, sum_range_succ, Polynomial.coeff_natDegree,
    hd, add_sub_cancel_right, calendarCoeffSum, hd, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j hj
  rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) j)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (Nat.le_of_lt_succ (mem_range.mp hj)))
    (abs_nonneg _)

/-- A polynomial with positive leading coefficient and positive degree reaches
every real threshold at some positive integer. -/
theorem calendarThreshold_exists {P : Polynomial ℝ} {d : ℕ}
    (hd : P.natDegree = d + 1) (hc : 0 < P.leadingCoeff) (t : ℝ) :
    ∃ n : ℕ, 0 < n ∧ t ≤ P.eval (n : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 ((|t| + calendarCoeffSum P) / P.leadingCoeff))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hn.le
  have hn0 : 0 < n := Nat.cast_pos.mp (zero_lt_one.trans_le hn1)
  have ht := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hn.le)
  have aux := mul_le_mul_of_nonneg_right ht (pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) d)
  have ht' := le_mul_of_one_le_right (abs_nonneg t) (one_le_pow₀ (n := d) hn1)
  have he := (abs_sub_le_iff.mp (calendarPolynomial_error hd hn0)).2
  rw [pow_succ] at he
  refine ⟨n, hn0, ?_⟩
  linarith only [aux, ht', he, le_abs_self t]

/-- The least positive integer `n` with `b^h ≤ P(n)`. -/
def polynomialCalendar {P : Polynomial ℝ} {d : ℕ}
    (hd : P.natDegree = d + 1) (hc : 0 < P.leadingCoeff) (b : ℝ) (h : ℕ) : ℕ :=
  Nat.find (calendarThreshold_exists hd hc (b ^ h))

theorem polynomialCalendar_spec {P : Polynomial ℝ} {d : ℕ}
    (hd : P.natDegree = d + 1) (hc : 0 < P.leadingCoeff) (b : ℝ) (h : ℕ) :
    0 < polynomialCalendar hd hc b h ∧
      b ^ h ≤ P.eval (polynomialCalendar hd hc b h : ℝ) :=
  Nat.find_spec (calendarThreshold_exists hd hc (b ^ h))

theorem polynomialCalendar_mono {P : Polynomial ℝ} {d : ℕ} {b : ℝ}
    (hd : P.natDegree = d + 1) (hc : 0 < P.leadingCoeff) (hb : 1 ≤ b) :
    Monotone (polynomialCalendar hd hc b) := by
  intro h k hhk
  obtain ⟨hk, he⟩ := polynomialCalendar_spec hd hc b k
  exact Nat.find_min' (calendarThreshold_exists hd hc (b ^ h))
    ⟨hk, (pow_le_pow_right₀ hb hhk).trans he⟩

theorem polynomialCalendar_zero {P : Polynomial ℝ} {d : ℕ}
    (hd : P.natDegree = d + 1) (hc : 0 < P.leadingCoeff) (b : ℝ) (h1 : 1 ≤ P.eval 1) :
    polynomialCalendar hd hc b 0 = 1 := by
  apply Nat.le_antisymm _ (polynomialCalendar_spec hd hc b 0).1
  exact Nat.find_min' (calendarThreshold_exists hd hc (b ^ 0))
    ⟨by decide, by simpa using h1⟩

/-- A crossing of `c x^(d+1)` is within a fixed distance of `x`. -/
theorem calendarThreshold_error {P : Polynomial ℝ} {d n : ℕ} {x : ℝ}
    (hd : P.natDegree = d + 1) (hc : 0 < P.leadingCoeff) (hx : 0 < x) (hn : 0 < n)
    (he : P.leadingCoeff * x ^ (d + 1) ≤ P.eval (n : ℝ))
    (hprev : ∀ j : ℕ, 0 < j → j < n → P.eval (j : ℝ) < P.leadingCoeff * x ^ (d + 1)) :
    |(n : ℝ) - x| ≤ calendarCoeffSum P / P.leadingCoeff + 1 := by
  have hc0 := div_nonneg (calendarCoeffSum_nonneg P) hc.le
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [abs_sub_le_iff]
  constructor
  · by_cases hn1 : 1 < n
    · let j := n - 1
      have hj : 0 < j := by unfold j; omega
      have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
      have hjn : (j : ℝ) = (n : ℝ) - 1 := Nat.cast_pred hn
      rcases le_total (j : ℝ) x with hsmall | hlarge
      · linarith
      have hp := hprev j hj (by unfold j; omega)
      have hjQ := (abs_sub_le_iff.mp (calendarPolynomial_error hd hj)).2
      have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hlarge d) (mul_pos hc hx).le
      rw [pow_succ] at hp hjQ
      have hdiv : (j : ℝ) - x ≤ calendarCoeffSum P / P.leadingCoeff := by
        apply (le_div_iff₀ hc).mpr
        apply le_of_mul_le_mul_right _ (pow_pos hj' d)
        linarith only [hp, hjQ, hpow]
      linarith only [hjn, hdiv]
    · have hn1' : (n : ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hn1
      linarith
  · rcases le_total x (n : ℝ) with hsmall | hlarge
    · linarith
    have hnQ := (abs_sub_le_iff.mp (calendarPolynomial_error hd hn)).1
    have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn'.le hlarge d) (mul_pos hc hx).le
    rw [pow_succ] at he hnQ
    have hdiv : x - (n : ℝ) ≤ calendarCoeffSum P / P.leadingCoeff := by
      apply (le_div_iff₀ hc).mpr
      apply le_of_mul_le_mul_right _ (pow_pos hn' d)
      linarith only [he, hnQ, hpow]
    linarith only [hdiv]

/-- Uniform threshold approximation deduced from polynomial data. -/
theorem polynomialCalendar_error {P : Polynomial ℝ} {d : ℕ} {α s b : ℝ}
    (hd : P.natDegree = d + 1) (hc : 0 < P.leadingCoeff)
    (hα : 0 < α) (hαpow : α ^ (d + 1) = 1 / P.leadingCoeff)
    (hs : 1 < s) (hb : s ^ (d + 1) = b) (h : ℕ) :
    |(polynomialCalendar hd hc b h : ℝ) - α * s ^ h| ≤
      calendarCoeffSum P / P.leadingCoeff + 1 := by
  have hx : 0 < α * s ^ h := mul_pos hα (pow_pos (zero_lt_one.trans hs) h)
  have hp : P.leadingCoeff * (α * s ^ h) ^ (d + 1) = b ^ h := by
    rw [mul_pow, hαpow, ← pow_mul, Nat.mul_comm h, pow_mul, hb]
    field_simp
  obtain ⟨hn, he⟩ := polynomialCalendar_spec hd hc b h
  refine calendarThreshold_error hd hc hx hn (hp.le.trans he) ?_
  intro j hj hjn
  rw [hp]
  exact lt_of_not_ge fun hge => Nat.find_min (calendarThreshold_exists hd hc (b ^ h))
    hjn ⟨hj, hge⟩

/-- The canonical positive `D`-th root, written with a real exponent. -/
def calendarRoot (D : ℕ) (x : ℝ) : ℝ := x ^ ((D : ℝ)⁻¹)

/-- The full estimate with actual polynomial thresholds and canonical roots.
Here the degree is `d + 1`, so even degree one is included. -/
theorem polynomialCalendar_two_terms {P : Polynomial ℝ} {d : ℕ} {b : ℝ}
    (hd : P.natDegree = d + 1) (hc : 0 < P.leadingCoeff) (hb : 1 < b)
    (N h : ℕ) (k : ℤ) (hidx : (h : ℤ) = ((d + 1 : ℕ) : ℤ) * N + k) :
    let α := calendarRoot (d + 1) (1 / P.leadingCoeff)
    let s := calendarRoot (d + 1) b
    let C := calendarCoeffSum P / P.leadingCoeff + 1
    |(calendarPosition (polynomialCalendar hd hc b) h : ℝ) -
      ((((d + 1 : ℕ) : ℝ) * α * s ^ k) * ((N : ℝ) * b ^ N) +
        (α * s ^ k * ((k : ℝ) - 1 / (s - 1))) * b ^ N)| ≤
      2 * C * (((d + 1 : ℕ) : ℝ) * N + |(k : ℝ)|) + |α / (s - 1)| := by
  intro α s C
  have hα : 0 < α := Real.rpow_pos_of_pos (one_div_pos.mpr hc) _
  have hαpow : α ^ (d + 1) = 1 / P.leadingCoeff :=
    Real.rpow_inv_natCast_pow (one_div_pos.mpr hc).le (Nat.succ_ne_zero d)
  have hs : 1 < s := Real.one_lt_rpow hb (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos d)))
  have hspow : s ^ (d + 1) = b :=
    Real.rpow_inv_natCast_pow (zero_le_one.trans hb.le) (Nat.succ_ne_zero d)
  exact calendarPosition_two_terms (polynomialCalendar_mono hd hc hb.le) hs
    (polynomialCalendar_error hd hc hα hαpow hs hspow) hspow N h k hidx

/-- Conversion of rational polynomial data to the real threshold convention. -/
theorem calendarRational_eval (P : Polynomial ℚ) (Q : ℕ → ℤ)
    (hQ : ∀ n : ℕ, (Q n : ℚ) = P.eval (n : ℚ)) (n : ℕ) :
    (P.map (Rat.castHom ℝ)).eval (n : ℝ) = (Q n : ℝ) := by
  have he := Polynomial.eval_map_apply (p := P) (Rat.castHom ℝ) (n : ℚ)
  rw [← hQ n] at he
  change (P.map (Rat.castHom ℝ)).eval ((n : ℚ) : ℝ) = ((Q n : ℚ) : ℝ) at he
  simpa only [Rat.cast_natCast, Rat.cast_intCast] using he

end

end PolySeam

#print axioms PolySeam.calendarPosition_eq_sum_lengths
#print axioms PolySeam.calendarPosition_eq
#print axioms PolySeam.calendarPosition_two_terms
#print axioms PolySeam.polynomialCalendar_two_terms
