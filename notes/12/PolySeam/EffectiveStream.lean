module
public import PolySeam.EffectivePrefix

@[expose] public section
/-! # Explicit bounds for ordinary digit concatenations

This module instantiates the stream estimates from the rational polynomial
coefficients. Computing the bounds only requires exact arithmetic.
-/
namespace PolySeam
open Finset

private theorem growth_bound (P : Polynomial ℚ) (Q : ℕ → ℤ)
    (hQ : ∀ n : ℕ, (Q n : ℚ) = P.eval (n : ℚ)) (n : ℕ) (hn : 0 < n) :
    |(Q n : ℝ)| ≤ (digitGrowthBound P.natDegree P.coeff:ℝ) * (n:ℝ)^P.natDegree := by
  let C := ∑ j ∈ range (P.natDegree + 1), |P.coeff j|
  have hc : C ≤ (digitGrowthBound P.natDegree P.coeff:ℚ) := by
    exact (Nat.le_ceil C).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hc' := (Rat.cast_le (K := ℝ)).mpr hc
  unfold C at hc'
  rw [Rat.cast_sum, Rat.cast_natCast] at hc'
  have h := congrArg (fun q : ℚ => (q:ℝ)) (hQ n)
  rw [Polynomial.eval_eq_sum_range, Rat.cast_intCast, Rat.cast_sum] at h
  rw [h]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (n:ℝ)^P.natDegree))
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_abs, abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)^j)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1
    (Nat.le_of_lt_succ (mem_range.mp hj))) (abs_nonneg _)

private theorem upper_threshold (P : Polynomial ℚ) (hd : 0 < P.natDegree)
    (hc : 0 < P.leadingCoeff) {b : ℕ} (hb : 1 < b) (h : ℕ) :
    ((polynomialThreshold P hd hc hb h : ℝ) + (P.natDegree : ℝ)) ^ P.natDegree ≤
      (digitThresholdBound P.natDegree P.leadingCoeff P.coeff : ℝ) * (b : ℝ) ^ h := by
  let s := calendarRoot P.natDegree (b : ℝ)
  let R := ⌈1 + 1/P.leadingCoeff + thresholdEstimate P.natDegree P.leadingCoeff P.coeff +
    P.natDegree⌉₊
  have hR : thresholdAlpha P + thresholdBound P + (P.natDegree : ℝ) ≤ (R:ℝ) := by
    have hr := (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil
      (1 + 1/P.leadingCoeff + thresholdEstimate P.natDegree P.leadingCoeff P.coeff +
        P.natDegree))
    simp only [Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_natCast,
      thresholdEstimate_cast] at hr
    exact (add_le_add (add_le_add (thresholdAlpha_le P hd hc) le_rfl) le_rfl).trans hr
  have hs : 1 < s := calendarRoot_gt_one hd hb
  have hin := (abs_sub_le_iff.mp (polynomialThreshold_error P hd hc hb h)).1
  have hmul := le_mul_of_one_le_right (add_nonneg (thresholdBound_pos P hc).le
    (Nat.cast_nonneg P.natDegree)) (one_le_pow₀ (n := h) hs.le)
  have hA : (polynomialThreshold P hd hc hb h : ℝ) + (P.natDegree : ℝ) ≤ (R:ℝ) * s ^ h := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hR (pow_nonneg (zero_lt_one.trans hs).le h))
    unfold s at hmul ⊢
    linarith only [hmul, hin]
  have hsD : s ^ P.natDegree = (b : ℝ) := calendarRoot_pow_degree hd (Nat.cast_nonneg b)
  calc
    _ ≤ ((R:ℝ) * s ^ h) ^ P.natDegree := pow_le_pow_left₀ (by positivity) hA _
    _ = _ := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm h, pow_mul, hsD, digitThresholdBound, Nat.cast_pow]

private theorem fdiff_bound {Q : ℕ → ℤ} {d : ℕ} {C : ℝ}
    (hc : 0 < C) (hC : ∀ n : ℕ, 0 < n → |(Q n : ℝ)| ≤ C * (n : ℝ) ^ d)
    (v n : ℕ) (hn : 0 < n) :
    |(fdiff v Q n : ℝ)| ≤ 2 ^ v * C * ((n : ℝ) + v) ^ d := by
  induction v generalizing n with
  | zero => simpa using hC n hn
  | succ v ih =>
    rw [fdiff_succ, Int.cast_sub]
    refine (abs_sub _ _).trans ?_
    have hl := ih (n + 1) (Nat.succ_pos _)
    have hr := ih n hn
    rw [Nat.cast_succ, add_right_comm] at hl
    rw [Nat.cast_succ, ← add_assoc]
    have hu : 2 ^ v * C * ((n : ℝ) + v) ^ d ≤
        2 ^ v * C * ((n : ℝ) + v + 1) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (le_add_of_nonneg_right zero_le_one) d) (by positivity)
    refine (add_le_add hl (hr.trans hu)).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

private theorem potential_bound (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ)
    (hb : 1 < b) (ha : ∀ h, 0 < A h) {C D : ℝ}
    (hc : 0 < C) (hC : ∀ n : ℕ, 0 < n → |(Q n : ℝ)| ≤ C * (n : ℝ) ^ d)
    (hd : 0 ≤ D) (hD : ∀ h, ((A h : ℝ) + d) ^ d ≤ D * (b : ℝ) ^ h) :
    ∀ h k : ℕ, h ≤ k → 0 < k →
      |(potential Q d (b ^ k) (A h) : ℝ)| ≤ ((d : ℝ) + 1) * (2 ^ d * C * D * 2) := by
  let E : ℝ := 2 ^ d * C * D * 2
  intro h k hhk hk
  have hz : (2 : ℝ) ≤ (b : ℝ) ^ k := by
    exact_mod_cast (show 2 ≤ b ^ k from one_lt_pow₀ hb hk.ne')
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb.le
  rw [potential, Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _v ∈ range (d + 1), E := by
      refine sum_le_sum ?_
      intro v hv
      have hvd : v ≤ d := Nat.le_of_lt_succ (mem_range.mp hv)
      have hz' : (1 : ℝ) ≤ (b : ℝ) ^ k - 1 := by linarith
      have hden : (0 : ℝ) < ((b : ℝ) ^ k - 1) ^ (v + 1) := by
        exact pow_pos (by linarith) _
      simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_intCast, Rat.cast_sub, Rat.cast_one,
        Rat.cast_natCast, Nat.cast_pow, abs_div, abs_of_pos hden]
      apply (div_le_iff₀ hden).mpr
      have hu : ((A h : ℝ) + v) ^ d ≤ D * (b : ℝ) ^ k :=
        (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr hvd)) d).trans
          ((hD h).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb' hhk) hd))
      have h2 : (b : ℝ) ^ k ≤ 2 * ((b : ℝ) ^ k - 1) ^ (v + 1) := by
        have hl : (b : ℝ) ^ k - 1 ≤ ((b : ℝ) ^ k - 1) ^ (v + 1) :=
          le_self_pow₀ hz' (Nat.succ_ne_zero v)
        linarith only [hl, hz]
      calc
        _ ≤ 2 ^ v * C * ((A h : ℝ) + v) ^ d := fdiff_bound hc hC v (A h) (ha h)
        _ ≤ 2 ^ d * C * (D * (b : ℝ) ^ k) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) hvd) hc.le) hu (by positivity) (by positivity)
        _ ≤ 2 ^ d * C * (D * (2 * ((b : ℝ) ^ k - 1) ^ (v + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hd) (by positivity)
        _ = _ := by unfold E; ring
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

private theorem potential_bound_poly (P : Polynomial ℚ) (hd : 0 < P.natDegree)
    (hc : 0 < P.leadingCoeff) {b : ℕ} (hb : 1 < b) (Q : ℕ → ℤ)
    (hQ : ∀ n : ℕ, (Q n:ℚ) = P.eval (n:ℚ)) :
    ∀ h k : ℕ, h ≤ k → 0 < k →
      |(potential Q P.natDegree (b ^ k) (polynomialThreshold P hd hc hb h) : ℝ)| ≤
      (potentialEstimate P.natDegree P.leadingCoeff P.coeff:ℝ) := by
  have hC : 0 < (digitGrowthBound P.natDegree P.coeff : ℝ) := by
    unfold digitGrowthBound
    positivity
  have h := potential_bound Q P.natDegree b _ hb (polynomialThreshold_pos P hd hc hb)
    hC (growth_bound P Q hQ) (Nat.cast_nonneg _) (upper_threshold P hd hc hb)
  simpa only [potentialEstimate, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_pow, Nat.cast_ofNat] using h

private theorem digit_bound_explicit (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ)
    (hb : 1 < b) (hA : Monotone A) (hq : ∀ n, fdiff (d + 1) Q n = 0)
    (hpos : ∀ n, A 0 ≤ n → 0 ≤ Q n)
    {K : ℝ} (hk : 0 ≤ K) (hK : ∀ h k : ℕ, h ≤ k → 0 < k →
      |(potential Q d (b ^ k) (A h) : ℝ)| ≤ K) :
    (∀ h, |digitCoeff Q d b A h| ≤ K + K) ∧
      ∀ H, |digitValue Q d b A -
        ∑ h ∈ range (H + 1), digitCoeff Q d b A h / (b : ℝ) ^ position A h| ≤
        (K + K) / (b : ℝ) ^ position A H := by
  have hk' : K ≤ K + K := le_add_of_nonneg_right hk
  constructor
  · intro h
    cases h with
    | zero =>
      rw [digitCoeff]
      simpa only [pow_one] using (hK 0 1 zero_le_one zero_lt_one).trans hk'
    | succ h =>
      rw [digitCoeff, seam, Rat.cast_sub]
      apply (abs_sub _ _).trans
      exact add_le_add (hK _ _ (Nat.le_succ _) (Nat.succ_pos _))
        (hK _ _ le_rfl (Nat.succ_pos _))
  · intro H
    obtain ⟨hl, hu⟩ := digit_sandwich Q d b A hb hA hq hpos H
    rw [digit_sum, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu),
      finite_seam_real Q d b A H hb hA hq, add_div]
    have hk'' := (le_abs_self _).trans ((hK H (H + 1) (Nat.le_succ _) (Nat.succ_pos _)).trans hk')
    have hd := div_le_div_of_nonneg_right hk'' (pow_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
      (position A H))
    linarith only [hl, hd]

/-- Any bound covering `degree+1` and twice the explicit potential bound
gives all stream estimates, including the common denominator. -/
theorem polynomialStream_bound (P : Polynomial ℚ) (hd : 0 < P.natDegree)
    (hc : 0 < P.leadingCoeff) {b : ℕ} (hb : 1 < b) (Q : ℕ → ℤ)
    (hQ : ∀ n : ℕ, (Q n:ℚ) = P.eval (n:ℚ)) (hpos : ∀ n : ℕ, 0 < n → 0 < Q n)
    {B : ℕ} (hdB : P.natDegree + 1 ≤ B)
    (hKB : 2 * potentialEstimate P.natDegree P.leadingCoeff P.coeff ≤ B) :
    StreamBound (fun _ : Unit => polynomialStream P hd hc hb Q hQ hpos) B := by
  let A := polynomialThreshold P hd hc hb
  let K := potentialEstimate P.natDegree P.leadingCoeff P.coeff
  have h0 : 0 < A 0 := polynomialThreshold_pos P hd hc hb 0
  have h2 : (K:ℝ) + K ≤ B := by
    rw [← two_mul]
    exact_mod_cast hKB
  obtain ⟨hu, ht⟩ := digit_bound_explicit Q P.natDegree b A hb
    (polynomialThreshold_mono P hd hc hb) (fdiff_poly_zero P Q hQ)
    (fun n hn => (hpos n (h0.trans_le hn)).le) (Nat.cast_nonneg K)
    (potential_bound_poly P hd hc hb Q hQ)
  refine ⟨by omega, fun _ h => (hu h).trans h2, ?_, ?_⟩
  · intro _ H
    exact (ht H).trans (div_le_div_of_nonneg_right h2 (by positivity))
  · intro _ H
    obtain ⟨d,hd',hle,hz⟩ := digitCoeff_den Q P.natDegree b A hb H
    exact ⟨d,hd',hle.trans (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right _ hdB)),hz⟩

/-- Combine the individual estimates under a single numerical bound. -/
theorem streamBound_family {ι : Type} {b B : ℕ} {S : ι → Stream b} (hb : 1 < b)
    (hB : 1 ≤ B) {C : ι → ℕ} (hC : ∀ i, C i ≤ B)
    (hS : ∀ i, StreamBound (fun _ : Unit => S i) (C i)) : StreamBound S B := by
  refine ⟨hB, ?_, ?_, ?_⟩
  · exact fun i h => ((hS i).amp () h).trans (Nat.cast_le.mpr (hC i))
  · exact fun i H => ((hS i).tail () H).trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hC i)) (pow_nonneg (Nat.cast_nonneg b) _))
  · intro i H
    obtain ⟨d,hd,hle,hz⟩ := (hS i).den () H
    exact ⟨d,hd,hle.trans (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right _ (hC i))),hz⟩

/-- Every positive integer-valued rational polynomial gives an affine stream
with computable prefix coefficients and a computable bound for both its
arithmetic estimates and the error of its two-term calendar formula. -/
theorem effective_concat_stream (P : Polynomial ℚ) (hd : 0 < P.natDegree)
    {b : ℕ} (hb : 1 < b) (Q : ℕ → ℤ)
    (hQ : ∀ n:ℕ, 0 < n → (Q n:ℚ) = P.eval (n:ℚ))
    (hpos : ∀ n:ℕ, 0 < n → 0 < Q n) :
    ∃ s : Stream b,
      affineC P b ≠ 0 ∧ concat Q b = (affineA P b : ℝ) + (affineC P b : ℝ) * s.x ∧
      s.d = P.natDegree ∧ s.w = lead b P.natDegree P.leadingCoeff ∧
      s.m = second b P.natDegree P.leadingCoeff ∧
      StreamBound (fun _ : Unit => s) (streamEstimate P b) ∧
      ∀ (n h : ℕ) (k : ℤ), (h:ℤ) = (P.natDegree:ℤ)*n+k →
        |(s.len h:ℝ) - (lead b P.natDegree P.leadingCoeff k * radixScale b n +
          second b P.natDegree P.leadingCoeff k * (b:ℝ)^n)| ≤
            (streamEstimate P b : ℝ) * ((h:ℝ)+1) := by
  let L := streamShift P
  let R := translatedPolynomial P L
  let V := fun n => Q (n+L)
  have hL : 0 < L := Nat.succ_pos _
  have hc := polynomial_leadingCoeff_pos P hd Q hQ hpos
  have hrd : R.natDegree = P.natDegree := translated_degree P L
  have hrc : R.leadingCoeff = P.leadingCoeff := translated_leading P L
  have hR : 0 < R.natDegree := hrd.symm ▸ hd
  have hC : 0 < R.leadingCoeff := hrc.symm ▸ hc
  have hV (n : ℕ) : (V n : ℚ) = R.eval (n : ℚ) := by
    rw [translated_eval]
    exact hQ _ (by omega)
  have hv (n : ℕ) (_ : 0 < n) : 0 < V n := hpos (n+L) (by omega)
  have hcalendar : calendarConstant R b ≤ streamEstimate P b := by
    rw [calendarConstant, hrd, hrc, translated_coeff]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hpower : 2 * potentialEstimate R.natDegree R.leadingCoeff R.coeff ≤
      streamEstimate P b := by
    rw [hrd, hrc, translated_coeff]
    exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨polynomialStream R hR hC hb V hV hv, affineC_ne P hb, ?_, hrd, ?_, ?_, ?_, ?_⟩
  · have hm : Monotone V := streamShift_mono P hd hc Q hQ
    rw [← concat_eq_stream R hR hC hb V hV hv (hm.monotoneOn _)]
    exact concat_affine_prefix P hb Q hQ
  · change lead b R.natDegree (R.leadingCoeff : ℝ) = _
    rw [hrd, hrc]
  · change second b R.natDegree (R.leadingCoeff : ℝ) = _
    rw [hrd, hrc]
  · exact polynomialStream_bound R hR hC hb V hV hv
      (hrd.symm ▸ degree_le_streamEstimate P b) hpower
  · intro n h k hidx
    have he := polynomialGrowth_error R hR hC hb n h k (by rw [hrd]; exact hidx)
    rw [hrd, hrc] at he
    exact he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcalendar) (by positivity))

end PolySeam

#print axioms PolySeam.polynomialStream_bound
#print axioms PolySeam.effective_concat_stream
