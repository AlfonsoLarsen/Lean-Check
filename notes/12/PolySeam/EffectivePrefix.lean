module
public import PolySeam.Concatenation
public import PolySeam.EffectiveCalendar
public import PolySeam.StreamBound

@[expose] public section
/-! # Computable translations and bounds for polynomial streams

The offset is found by descending through integer forward differences.
The affine coefficients are evaluated directly on the removed digit blocks.
All numerical definitions use natural, integer or rational arithmetic.
-/
namespace PolySeam
open Finset

/-- Input sequence on the positive indices, with an unused value at zero. -/
def digitInput (P : Polynomial ℚ) (n : ℕ) : ℤ :=
  ⌊P.eval (n : ℚ)⌋

/-- After `j` steps, the difference of order `d-j` is positive from
this index onward, assuming the difference of order `d` is positive. -/
def differenceStart (Q : ℕ → ℤ) (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let L := differenceStart Q d j
    L + (-(fdiff (d - (j+1)) Q L)).toNat + 1

/-- The shift by one avoids any assumption on the original constant term. -/
def streamShift (P : Polynomial ℚ) : ℕ :=
  differenceStart (fun n => digitInput P (n+1)) P.natDegree (P.natDegree - 1) + 1

/-- Value of the deleted prefix. -/
def affineA (P : Polynomial ℚ) (b : ℕ) : ℚ :=
  ∑ i ∈ range (streamShift P),
    ((digitInput P (i+1)).toNat : ℚ) / (b:ℚ)^concatLength (digitInput P) b (i+1)

/-- Factor by which the remaining digits must be scaled. -/
def affineC (P : Polynomial ℚ) (b : ℕ) : ℚ :=
  ((b:ℚ)^concatLength (digitInput P) b (streamShift P))⁻¹

/-- Coefficients of the translated polynomial, evaluated by the binomial formula. -/
def shiftCoeff (P : Polynomial ℚ) (L i : ℕ) : ℚ :=
  ∑ j ∈ range (P.natDegree + 1), P.coeff j * ((L:ℚ)^(j-i) * j.choose i)

/-- Upper bound for `|P(n)| / n^d` on positive integers. -/
def digitGrowthBound (d : ℕ) (a : ℕ → ℚ) : ℕ :=
  ⌈∑ j ∈ range (d+1), |a j|⌉₊ + 1

/-- Upper bound for `(A(h)+d)^d / b^h`. -/
def digitThresholdBound (d : ℕ) (c : ℚ) (a : ℕ → ℚ) : ℕ :=
  ⌈1 + 1/c + thresholdEstimate d c a + d⌉₊ ^ d

/-- Upper bound for both potential values used at any one seam. -/
def potentialEstimate (d : ℕ) (c : ℚ) (a : ℕ → ℚ) : ℕ :=
  (d+1) * (2^d * digitGrowthBound d a * digitThresholdBound d c a * 2)

/-- The prefix bound accounts for reduced rational numerators and denominators. -/
def prefixEstimate (P : Polynomial ℚ) (b : ℕ) : ℕ :=
  max (max (affineA P b).num.natAbs (affineA P b).den)
    (max (affineC P b).num.natAbs (affineC P b).den)

/-- One integer for the calendar, the stream coefficients, truncation error,
denominator exponent and the two affine coefficients. -/
def streamEstimate (P : Polynomial ℚ) (b : ℕ) : ℕ :=
  let a := shiftCoeff P (streamShift P)
  let d := P.natDegree
  let c := P.leadingCoeff
  max (max (d+1) (prefixEstimate P b))
    (max (calendarEstimate d b c a) (2 * potentialEstimate d c a))

theorem prefixEstimate_le (P : Polynomial ℚ) (b : ℕ) :
    prefixEstimate P b ≤ streamEstimate P b :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem degree_le_streamEstimate (P : Polynomial ℚ) (b : ℕ) :
    P.natDegree + 1 ≤ streamEstimate P b :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem affineC_ne (P : Polynomial ℚ) {b : ℕ} (hb : 1 < b) :
    affineC P b ≠ 0 := by
  have hb' : (0:ℚ) < b := by exact_mod_cast (zero_lt_one.trans hb)
  unfold affineC
  positivity

/-- The abstract shift is used only in proofs. The numerical quantities
are computed using `shiftCoeff`. -/
noncomputable def translatedPolynomial (P : Polynomial ℚ) (L : ℕ) : Polynomial ℚ :=
  P.comp (Polynomial.X + Polynomial.C (L:ℚ))

theorem translated_degree (P : Polynomial ℚ) (L : ℕ) :
    (translatedPolynomial P L).natDegree = P.natDegree := by
  rw [translatedPolynomial, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]

theorem translated_leading (P : Polynomial ℚ) (L : ℕ) :
    (translatedPolynomial P L).leadingCoeff = P.leadingCoeff := by
  rw [translatedPolynomial,
    Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; decide),
    Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]

theorem translated_coeff (P : Polynomial ℚ) (L : ℕ) :
    (translatedPolynomial P L).coeff = shiftCoeff P L := by
  funext i
  rw [translatedPolynomial, Polynomial.comp_eq_sum_left, Polynomial.coeff_sum,
    Polynomial.sum_over_range _ (by simp)]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, shiftCoeff]

theorem translated_eval (P : Polynomial ℚ) (L n : ℕ) :
    (translatedPolynomial P L).eval (n:ℚ) = P.eval ((n+L:ℕ):ℚ) := by
  rw [translatedPolynomial, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add]

/-- The explicit cutoffs certify all lower differences by induction. -/
theorem differenceStart_spec (Q : ℕ → ℤ) {d : ℕ} (hp : ∀ n, 0 < fdiff d Q n)
    {j : ℕ} (hj : j ≤ d) (n : ℕ) (hn : differenceStart Q d j ≤ n) :
    0 < fdiff (d-j) Q n := by
  induction j generalizing n with
  | zero => simpa only [Nat.sub_zero] using hp n
  | succ j ih =>
    let L := differenceStart Q d j
    let k := d - (j+1)
    have hstep (m : ℕ) (hm : L ≤ m) : fdiff k Q m < fdiff k Q (m+1) := by
      have hh := ih (by omega) m hm
      rw [show d-j = k+1 by unfold k; omega, fdiff_succ] at hh
      exact sub_pos.mp hh
    have hg (m : ℕ) (hm : L ≤ m) :
        fdiff k Q L + (m : ℤ) - (L : ℤ) ≤ fdiff k Q m := by
      induction m, hm using Nat.le_induction with
      | base => omega
      | succ m hm hi =>
        have := hstep m hm
        omega
    change L + (-(fdiff k Q L)).toNat + 1 ≤ n at hn
    have h := hg n (by omega)
    change 0 < fdiff k Q n
    omega

theorem digitInput_eq (P : Polynomial ℚ) (Q : ℕ → ℤ)
    (hQ : ∀ n:ℕ, 0 < n → (Q n:ℚ) = P.eval (n:ℚ)) {n : ℕ} (hn : 0 < n) :
    digitInput P n = Q n := by
  rw [digitInput, ← hQ n hn, Int.floor_intCast]

/-- The shift is evaluated directly from the positive values of the input. -/
theorem streamShift_mono (P : Polynomial ℚ) (hd : 0 < P.natDegree)
    (hc : 0 < P.leadingCoeff) (Q : ℕ → ℤ)
    (hQ : ∀ n:ℕ, 0 < n → (Q n:ℚ) = P.eval (n:ℚ)) :
    Monotone (fun n => Q (n + streamShift P)) := by
  let R := translatedPolynomial P 1
  let V := fun n => digitInput P (n+1)
  have hV (n : ℕ) : (V n : ℚ) = R.eval (n : ℚ) := by
    rw [translated_eval, ← hQ _ (Nat.succ_pos _)]
    exact congrArg Int.cast (digitInput_eq P Q hQ (Nat.succ_pos n))
  have hp (n) : 0 < fdiff P.natDegree V n := by
    have hx := fdiff_cast_poly R V hV R.natDegree n
    rw [R.fwdDiff_iter_degree_eq_factorial, Pi.smul_apply, Pi.natCast_apply,
      smul_eq_mul, translated_leading, translated_degree] at hx
    have ht : (0 : ℚ) < fdiff P.natDegree V n := by
      rw [hx]
      exact mul_pos hc (Nat.cast_pos.mpr (Nat.factorial_pos _))
    exact_mod_cast ht
  let L := differenceStart V P.natDegree (P.natDegree-1)
  refine monotone_nat_of_le_succ ?_
  intro n
  have hh := differenceStart_spec V hp (Nat.sub_le P.natDegree 1) (n+L) (Nat.le_add_left _ _)
  rw [show P.natDegree - (P.natDegree-1) = 1 by omega, fdiff_succ, fdiff_zero, fdiff_zero] at hh
  change 0 < V (n+L+1) - V (n+L) at hh
  unfold V at hh
  rw [digitInput_eq P Q hQ (Nat.succ_pos _), digitInput_eq P Q hQ (Nat.succ_pos _)] at hh
  change Q (n + (L+1)) ≤ Q (n+1 + (L+1))
  rw [← Nat.add_assoc, show n+1+(L+1) = n+L+1+1 by omega]
  exact (sub_pos.mp hh).le

theorem affineEstimate (P : Polynomial ℚ) (b : ℕ) :
    (affineA P b).num.natAbs ≤ streamEstimate P b ∧
    (affineA P b).den ≤ streamEstimate P b ∧
    (affineC P b).num.natAbs ≤ streamEstimate P b ∧
    (affineC P b).den ≤ streamEstimate P b := by
  obtain ⟨ha,hc⟩ := max_le_iff.mp (prefixEstimate_le P b)
  exact ⟨(max_le_iff.mp ha).1, (max_le_iff.mp ha).2, max_le_iff.mp hc⟩

private theorem shifted_concat (Q : ℕ → ℤ) (b L : ℕ) (hb : 1 < b) :
    concat Q b =
      ((∑ i ∈ range L, ((Q (i+1)).toNat : ℚ) / (b:ℚ)^concatLength Q b (i+1) : ℚ) : ℝ) +
      ((((b:ℚ)^concatLength Q b L)⁻¹ : ℚ) : ℝ) * concat (fun n => Q (n+L)) b := by
  let R := fun n => Q (n + L)
  let β := ((b : ℚ) ^ concatLength Q b L)⁻¹
  have hh (i : ℕ) : concatLength Q b (i + L) = concatLength Q b L + concatLength R b i := by
    unfold concatLength
    rw [Nat.add_comm i L, sum_range_add]
    congr 1
    refine sum_congr rfl ?_
    intro j _
    rw [show L + j + 1 = j + 1 + L by omega]
  have ht (i : ℕ) : concatTerm Q b (i + L) = (β : ℝ) * concatTerm R b i := by
    unfold concatTerm β R
    rw [show i + L + 1 = i + 1 + L by omega, hh, pow_add, Rat.cast_inv, Rat.cast_pow,
      Rat.cast_natCast]
    dsimp only [R]
    ring
  rw [concat, ← (concatTerm_summable Q b hb).sum_add_tsum_nat_add L]
  simp_rw [ht]
  rw [tsum_mul_left]
  simp only [β, R, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, concatTerm, concat]

theorem concat_affine_prefix (P : Polynomial ℚ) {b : ℕ} (hb : 1 < b) (Q : ℕ → ℤ)
    (hQ : ∀ n:ℕ, 0 < n → (Q n:ℚ) = P.eval (n:ℚ)) :
    concat Q b = (affineA P b : ℝ) + (affineC P b : ℝ) *
      concat (fun n => Q (n + streamShift P)) b := by
  have hlen (m) : concatLength (digitInput P) b m = concatLength Q b m := by
    unfold concatLength
    exact sum_congr rfl fun i _ => by rw [digitInput_eq P Q hQ (Nat.succ_pos i)]
  unfold affineA affineC
  simp_rw [hlen, digitInput_eq P Q hQ (Nat.succ_pos _)]
  exact shifted_concat Q b _ hb

end PolySeam

#print axioms PolySeam.streamShift_mono
#print axioms PolySeam.concat_affine_prefix
