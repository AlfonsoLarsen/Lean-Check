module

public import PolySeam.Potential
public import PolySeam.Model
public import PolySeam.PolynomialGrowth

@[expose] public section

/-! # From a polynomial digit sequence to a bounded rational stream -/

noncomputable section
namespace PolySeam

open Filter Topology Finset

/-- The initial potential is indexed by zero. All later terms are signed seams. -/
def digitCoeff (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ) : ℕ → ℝ
  | 0 => (potential Q d b (A 0) : ℝ)
  | h + 1 => (seam Q d b A (h + 1) : ℝ)

/-- Value of the infinite series. The prefix interpretation is proved below. -/
def digitValue (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ) : ℝ :=
  (potential Q d b (A 0) : ℝ) + ∑' j, seamTerm Q d b A j

theorem digitCoeff_den (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ) (hb : 1 < b) (M : ℕ) :
    ∃ D : ℕ, 0 < D ∧ D ≤ b ^ ((d + 1) * (M + 1) ^ 2) ∧
      ∀ h ≤ M, ∃ z : ℤ, digitCoeff Q d b A h * D = (z : ℝ) := by
  let f : ℕ → ℕ := fun j => (b ^ (j + 1) - 1) ^ (d + 1)
  let D := ∏ j ∈ range (M + 1), f j
  have hz (j : ℕ) : 1 < b ^ (j + 1) := one_lt_pow₀ hb (Nat.succ_ne_zero j)
  have hc (j : ℕ) (hj : j ≤ M) (n : ℕ) :
      ∃ z : ℤ, (potential Q d (b ^ (j + 1)) n : ℝ) * D = (z : ℝ) := by
    obtain ⟨u, hu⟩ := (show f j ∣ D from dvd_prod_of_mem f (mem_range.mpr (Nat.lt_succ_of_le hj)))
    have hp := congrArg (fun x : ℚ => (x : ℝ))
      (potential_den Q d (b ^ (j + 1)) n (hz j))
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one,
      Rat.cast_intCast] at hp
    refine ⟨potentialNum Q d (b ^ (j + 1)) n * (u : ℤ), ?_⟩
    rw [hu, Nat.cast_mul, ← mul_assoc, Int.cast_mul, Int.cast_natCast, ← hp]
    simp only [f, Nat.cast_pow, Nat.cast_sub (hz j).le, Nat.cast_one]
  refine ⟨D, prod_pos (fun j _ => pow_pos (Nat.sub_pos_of_lt (hz j)) _), ?_, ?_⟩
  · calc
      D ≤ ∏ _j ∈ range (M + 1), (b ^ (M + 1)) ^ (d + 1) := by
        refine prod_le_prod fun j hj => Nat.pow_le_pow_left ((Nat.sub_le _ _).trans ?_) _
        exact Nat.pow_le_pow_right (by omega) (mem_range.mp hj)
      _ = _ := by
        rw [prod_const, card_range, ← pow_mul, ← pow_mul]
        congr 1
        ring
  · intro h hh
    cases h with
    | zero => simpa only [digitCoeff, zero_add, pow_one] using hc 0 (Nat.zero_le _) (A 0)
    | succ h =>
      obtain ⟨v, hv⟩ := hc (h + 1) hh (A (h + 1))
      obtain ⟨u, hu⟩ := hc h (by omega) (A (h + 1))
      refine ⟨v - u, ?_⟩
      rw [digitCoeff, seam, Rat.cast_sub, sub_mul, hv, hu, Int.cast_sub]

/-- An elementary majorant from the finite Newton expansion. -/
theorem digit_growth (Q : ℕ → ℤ) (d : ℕ) (hq : ∀ n, fdiff (d + 1) Q n = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → |(Q n : ℝ)| ≤ C * (n : ℝ) ^ d := by
  let c (k : ℕ) := |(fdiff k Q 0 : ℝ)|
  have hc : 0 ≤ ∑ k ∈ range (d + 1), c k := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨(∑ k ∈ range (d + 1), c k) + 1, by positivity, ?_⟩
  intro n hn
  have h := shift_eq_sum_fdiff Q d 0 n hq
  rw [zero_add] at h
  rw [h, Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ d))
  rw [sum_mul]
  refine sum_le_sum ?_
  intro k hk
  rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
  have hk' : k ≤ d := Nat.le_of_lt_succ (mem_range.mp hk)
  have hh : n.choose k ≤ n ^ d := (Nat.choose_le_pow n k).trans (Nat.pow_le_pow_right hn hk')
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (abs_nonneg _)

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

/-- A single constant bounds every continuation at a boundary. This includes both
the old width and any larger width, even across arbitrarily many empty blocks. -/
theorem uniform_potential_bound (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ)
    (hb : 1 < b) (hq : ∀ n, fdiff (d + 1) Q n = 0) (ha : ∀ h, 0 < A h)
    (hupper : ∃ D : ℝ, 0 < D ∧ ∀ h, ((A h : ℝ) + d) ^ d ≤ D * (b : ℝ) ^ h) :
    ∃ K : ℝ, 0 < K ∧ ∀ h k : ℕ, h ≤ k → 0 < k →
      |(potential Q d (b ^ k) (A h) : ℝ)| ≤ K := by
  obtain ⟨C, hc, hC⟩ := digit_growth Q d hq
  obtain ⟨D, hd, hD⟩ := hupper
  let E : ℝ := 2 ^ d * C * D * 2
  have he : 0 < E := by unfold E; positivity
  refine ⟨((d : ℝ) + 1) * E, by positivity, ?_⟩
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
          ((hD h).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb' hhk) hd.le))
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
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hd.le) (by positivity)
        _ = _ := by unfold E; ring
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- Real prefixes increase even if a block in the calendar is empty. -/
theorem prefix_mono (Q : ℕ → ℤ) (b : ℕ) (A : ℕ → ℕ)
    (hb : 1 < b) (hA : Monotone A) (hpos : ∀ n, A 0 ≤ n → 0 ≤ Q n) :
    Monotone (fun H => (prefixVal Q b A H : ℝ) / (b : ℝ) ^ position A H) := by
  apply monotone_nat_of_le_succ
  intro H
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hn : 0 ≤ (block Q (b ^ (H + 1)) (A H) (A (H + 1) - A H) : ℝ) := by
    exact_mod_cast block_nonneg Q (b ^ (H + 1)) (A H) (A (H + 1) - A H)
      (fun n h => hpos n ((hA (Nat.zero_le H)).trans h))
  rw [prefixVal, position_succ, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_pow,
    Int.cast_natCast, pow_add (b : ℝ) (position A H), pow_mul (b : ℝ) (H + 1),
    div_le_div_iff₀ (by positivity) (by positivity), add_mul]
  exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (mul_nonneg hn (by positivity))

theorem digit_sum (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ) (H : ℕ) :
    (∑ h ∈ range (H + 1), digitCoeff Q d b A h / (b : ℝ) ^ position A h) =
    (potential Q d b (A 0) : ℝ) + ∑ j ∈ range H, seamTerm Q d b A j := by
  rw [sum_range_succ', add_comm]
  simp only [digitCoeff, seamTerm, position, range_zero, sum_empty, pow_zero, div_one]

/-- The exact stream is between the prefix and that prefix with a continuation. -/
theorem digit_sandwich (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ)
    (hb : 1 < b) (hA : Monotone A) (hq : ∀ n, fdiff (d + 1) Q n = 0)
    (hpos : ∀ n, A 0 ≤ n → 0 ≤ Q n) (H : ℕ) :
    (prefixVal Q b A H : ℝ) / (b : ℝ) ^ position A H ≤ digitValue Q d b A ∧
    digitValue Q d b A ≤ (potential Q d b (A 0) : ℝ) + ∑ j ∈ range H, seamTerm Q d b A j := by
  refine ⟨(prefix_mono Q b A hb hA hpos).ge_of_tendsto
    (infinite_seam Q d b A hb hA hq hpos) H, ?_⟩
  have ht := (seam_summable Q d b A hb hA hq hpos).hasSum.tendsto_sum_nat
  have hm : Antitone (fun k => ∑ j ∈ range k, seamTerm Q d b A j) := by
    apply antitone_nat_of_succ_le
    intro k
    simp only [sum_range_succ]
    apply add_le_of_nonpos_right
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply Rat.cast_nonpos.mpr
    exact sub_nonpos.mpr (potential_antitone Q d (b ^ (k + 1)) (b ^ (k + 1 + 1)) _
      (one_lt_pow₀ hb (Nat.succ_ne_zero k))
      ((pow_right_strictMono₀ hb).monotone (Nat.le_succ (k + 1))) hq
      (fun n hn => hpos n ((hA (Nat.zero_le (k + 1))).trans hn)))
  exact add_le_add le_rfl (hm.le_of_tendsto ht H)

/-- A simultaneous coefficient bound and a geometric bound for the entire tail. -/
theorem digit_bound (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ)
    (hb : 1 < b) (hA : Monotone A) (hq : ∀ n, fdiff (d + 1) Q n = 0)
    (ha : ∀ h, 0 < A h) (hpos : ∀ n, A 0 ≤ n → 0 ≤ Q n)
    (hupper : ∃ D : ℝ, 0 < D ∧ ∀ h, ((A h : ℝ) + d) ^ d ≤ D * (b : ℝ) ^ h) :
    ∃ C : ℝ, 0 < C ∧ (∀ h, |digitCoeff Q d b A h| ≤ C) ∧
      ∀ H, |digitValue Q d b A -
        ∑ h ∈ range (H + 1), digitCoeff Q d b A h / (b : ℝ) ^ position A h| ≤
        C / (b : ℝ) ^ position A H := by
  obtain ⟨K, hk, hK⟩ := uniform_potential_bound Q d b A hb hq ha hupper
  have hk' : K ≤ K + K := le_add_of_nonneg_right hk.le
  refine ⟨K + K, by positivity, ?_, ?_⟩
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

variable (P : Polynomial ℚ) (hd : 0 < P.natDegree) (hc : 0 < P.leadingCoeff)
    {b : ℕ} (hb : 1 < b) (Q : ℕ → ℤ)
    (hQ : ∀ n : ℕ, (Q n : ℚ) = P.eval (n : ℚ)) (hpos : ∀ n : ℕ, 0 < n → 0 < Q n)

include hQ hpos in
theorem polynomial_lower (h : ℕ) (hh : 0 < h) :
    digitCoeff Q P.natDegree b (polynomialThreshold P hd hc hb) h ≤ 1 / (b : ℝ) - 1 := by
  let A := polynomialThreshold P hd hc hb
  have hs := polynomialThreshold_spec P hd hc hb h
  rw [← hQ] at hs
  have hT : (b : ℤ) ^ h ≤ Q (A h) := by exact_mod_cast hs
  have ha := polynomialThreshold_pos P hd hc hb h
  have hneg := seam_bound Q P.natDegree b A h hb hh (fdiff_poly_zero P Q hQ)
    (fun n hn => (hpos n (ha.trans_le hn)).le) hT
  cases h with
  | zero => omega
  | succ h =>
    rw [digitCoeff]
    have hl := (Rat.cast_le (K := ℝ)).mpr hneg
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one, A] using hl

include hQ hpos in
theorem polynomial_bound :
    let A := polynomialThreshold P hd hc hb
    let d := P.natDegree
    ∃ C : ℝ, 0 < C ∧ (∀ h, |digitCoeff Q d b A h| ≤ C) ∧
      ∀ H, |digitValue Q d b A -
        ∑ h ∈ range (H + 1), digitCoeff Q d b A h / (b : ℝ) ^ position A h| ≤
        C / (b : ℝ) ^ position A H :=
  digit_bound Q P.natDegree b _ hb (polynomialThreshold_mono P hd hc hb)
    (fdiff_poly_zero P Q hQ) (polynomialThreshold_pos P hd hc hb)
    (fun n hn => (hpos n ((polynomialThreshold_pos P hd hc hb 0).trans_le hn)).le)
    (polynomialThreshold_upper P hd hc hb)

include hQ hpos in
theorem polynomial_prefix_limit :
    let A := polynomialThreshold P hd hc hb
    Tendsto (fun H => (prefixVal Q b A H : ℝ) / (b : ℝ) ^ calendarPosition A H) atTop
      (𝓝 (digitValue Q P.natDegree b A)) :=
  infinite_seam Q P.natDegree b _ hb (polynomialThreshold_mono P hd hc hb)
    (fdiff_poly_zero P Q hQ)
    (fun n hn => (hpos n ((polynomialThreshold_pos P hd hc hb 0).trans_le hn)).le)

/-- Assemble a stream with the leading and subleading weights of `P`.
When the values increase on the positive integers, the block limit is the
ordinary concatenation. The initial value `Q 0` need not be positive. -/
def polynomialStream : Stream b where
  toGrowth := polynomialGrowth P hd hc hb
  u := digitCoeff Q P.natDegree b (polynomialThreshold P hd hc hb)
  x := digitValue Q P.natDegree b (polynomialThreshold P hd hc hb)
  lower := polynomial_lower P hd hc hb Q hQ hpos
  bound := polynomial_bound P hd hc hb Q hQ hpos
  den := ⟨P.natDegree + 1, digitCoeff_den Q P.natDegree b _ hb⟩

end PolySeam
end

#print axioms PolySeam.digitCoeff_den
#print axioms PolySeam.uniform_potential_bound
#print axioms PolySeam.polynomial_bound
#print axioms PolySeam.polynomial_prefix_limit
#print axioms PolySeam.polynomialStream
