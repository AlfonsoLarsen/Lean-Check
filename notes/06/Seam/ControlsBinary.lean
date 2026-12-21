module

public import Seam.Controls
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Ring

/-! Reciprocal binary recurrences. The sign of the smaller Binet term
can change with the index. The fixed rational-function theorem suffices
when the indices eventually have one parity. -/

@[expose] public section

open Filter Topology

namespace Seam

/-- Pell numbers, with initial values 0 and 1. -/
def pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pell (n+1) + pell n

/-- Lucas numbers, with initial values 2 and 1. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n+1) + lucas n

theorem pell_binet (n : ℕ) : (pell n : ℝ) =
    ((1 + Real.sqrt 2)^n - (1 - Real.sqrt 2)^n) / (2 * Real.sqrt 2) := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h1 : (1 + Real.sqrt 2)^2 = 2 * (1 + Real.sqrt 2) + 1 := by nlinarith
  have h2 : (1 - Real.sqrt 2)^2 = 2 * (1 - Real.sqrt 2) + 1 := by nlinarith
  induction n using Nat.twoStepInduction with
  | zero => simp [pell]
  | one =>
    rw [pell, Nat.cast_one, pow_one, pow_one, eq_div_iff (by positivity)]
    ring
  | more n ih0 ih1 =>
    rw [pell, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ih1, ih0,
      pow_add _ n 2, pow_add _ n 2, h1, h2, pow_succ, pow_succ]
    ring

theorem lucas_binet (n : ℕ) :
    (lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simp only [lucas, Nat.cast_one, pow_one, Real.goldenRatio, Real.goldenConj]; ring
  | more n ih0 ih1 =>
    rw [lucas, Nat.cast_add, ih1, ih0, pow_add _ n 2, pow_add _ n 2,
      Real.goldenRatio_sq, Real.goldenConj_sq, pow_succ, pow_succ]
    ring

/-- A Binet formula with roots a and -1/a. For Fibonacci and Pell
the parameter e is 1, and for Lucas it is -1. -/
structure BinaryLaw (A : ℕ → ℕ) (a c e : ℝ) : Prop where
  large : 1 < a
  alg : IsAlgebraic ℚ a
  coeff : IsAlgebraic ℚ c
  ne : c ≠ 0
  sign : e = 1 ∨ e = -1
  formula : ∀ n, (A n : ℝ) = (a^n - e * (-a⁻¹)^n) / c

theorem controls_sqrt_alg (m : ℕ) : IsAlgebraic ℚ (Real.sqrt m) := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  exact isAlgebraic_natCast m

theorem controls_golden_alg : IsAlgebraic ℚ Real.goldenRatio := by
  have h5 : IsAlgebraic ℚ (Real.sqrt 5) := by simpa using controls_sqrt_alg 5
  have h2 : IsAlgebraic ℚ (2 : ℝ) := by simpa using
    (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)
  rw [Real.goldenRatio, div_eq_mul_inv]
  exact (isAlgebraic_one.add h5).mul h2.inv

theorem fibonacci_law : BinaryLaw Nat.fib Real.goldenRatio (Real.sqrt 5) 1 where
  large := Real.one_lt_goldenRatio
  alg := controls_golden_alg
  coeff := by simpa using controls_sqrt_alg 5
  ne := by positivity
  sign := Or.inl rfl
  formula n := by
    rw [Real.coe_fib_eq, Real.inv_goldenRatio, neg_neg, one_mul]

theorem lucas_law : BinaryLaw lucas Real.goldenRatio 1 (-1) where
  large := Real.one_lt_goldenRatio
  alg := controls_golden_alg
  coeff := isAlgebraic_one
  ne := one_ne_zero
  sign := Or.inr rfl
  formula n := by
    rw [lucas_binet, Real.inv_goldenRatio, neg_neg, neg_one_mul, sub_neg_eq_add, div_one]

theorem pell_law : BinaryLaw pell (1 + Real.sqrt 2) (2 * Real.sqrt 2) 1 where
  large := lt_add_of_pos_right _ (by positivity)
  alg := isAlgebraic_one.add (by simpa using controls_sqrt_alg 2)
  coeff := by
    have h2 : IsAlgebraic ℚ (2 : ℝ) := by
      simpa using (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)
    exact h2.mul (by simpa using controls_sqrt_alg 2)
  ne := by positivity
  sign := Or.inl rfl
  formula n := by
    have h : (1 - Real.sqrt 2) = -(1 + Real.sqrt 2)⁻¹ := by
      have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      field_simp
      nlinarith
    rw [pell_binet, h, one_mul]

theorem BinaryLaw.reciprocal {A : ℕ → ℕ} {a c e : ℝ} (H : BinaryLaw A a c e)
    (n : ℕ) : 1 / (A n : ℝ) =
      c * (a⁻¹ ^ n / (1 - e * (-1 : ℝ)^n * (a⁻¹ ^ n)^2)) := by
  have ha : 0 < a := zero_lt_one.trans H.large
  have ha' : a⁻¹ ^ n ≠ 0 := by positivity
  rw [H.formula, one_div_div, ← mul_div_assoc]
  have hden : 1 - e * (-1 : ℝ)^n * (a⁻¹ ^ n)^2 =
      (a ^ n - e * (-a⁻¹) ^ n) * a⁻¹ ^ n := by
    have hi : a ^ n * a⁻¹ ^ n = 1 := by rw [inv_pow, mul_inv_cancel₀ (by positivity)]
    rw [sub_mul, hi, neg_pow]
    ring
  rw [hden, mul_div_mul_right _ _ ha']

theorem BinaryLaw.sign_at {A : ℕ → ℕ} {a c e : ℝ} (H : BinaryLaw A a c e)
    (n : ℕ) : e * (-1 : ℝ) ^ n = 1 ∨ e * (-1 : ℝ) ^ n = -1 := by
  rcases H.sign with he|he <;>
    rcases neg_one_pow_eq_or ℝ n with h|h <;> simp [he, h]

theorem BinaryLaw.transfer {A : ℕ → ℕ} {a c e : ℝ} (H : BinaryLaw A a c e)
    (u : ℕ → ℕ)
    (ht : Transcendental ℚ
      (∑' k, a⁻¹ ^ u k / (1 - e * (-1 : ℝ)^u k * (a⁻¹ ^ u k)^2))) :
    Transcendental ℚ (∑' k, 1 / (A (u k) : ℝ)) := by
  simp_rw [H.reciprocal]
  rw [tsum_mul_left]
  intro h
  apply ht
  simpa only [inv_mul_cancel_left₀ H.ne] using H.coeff.inv.mul h

theorem controls_binary (mixed : SignStatement)
    {A : ℕ → ℕ} {a c e : ℝ} (H : BinaryLaw A a c e)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / (A (u k) : ℝ)) := by
  apply H.transfer
  let s (k : ℕ) : ℂ := ↑(e * (-1 : ℝ)^u k)
  have hs (k : ℕ) : s k = 1 ∨ s k = -1 := by
    rcases H.sign_at (u k) with h|h <;> unfold s <;> rw [h] <;> simp
  have hp := inv_pos.mpr (zero_lt_one.trans H.large)
  have ht := mixed (↑(a⁻¹) : ℂ) (IsAlgebraic.algebraMap (A := ℂ) H.alg.inv)
    (Complex.ofReal_ne_zero.mpr hp.ne')
    (by rw [Complex.norm_of_nonneg hp.le]; exact inv_lt_one_of_one_lt₀ H.large)
    u hmono hu r hr hn hlim s hs
  apply controls_real
  rw [Complex.ofReal_tsum]
  simpa [s] using ht

/-- An algebraic prefix does not affect the conclusion. -/
theorem controls_prefix (A u : ℕ → ℕ) (N : ℕ)
    (ht : Transcendental ℚ (∑' k, 1 / (A (u (k+N)) : ℝ))) :
    Transcendental ℚ (∑' k, 1 / (A (u k) : ℝ)) := by
  let f (k : ℕ) := 1 / (A (u k) : ℝ)
  have hsum : Summable f := by
    rw [← summable_nat_add_iff N]
    by_contra hn
    apply ht
    change IsAlgebraic ℚ (∑' k, f (k + N))
    rw [tsum_eq_zero_of_not_summable hn]
    exact isAlgebraic_zero
  have hp (n : ℕ) : IsAlgebraic ℚ (∑ k ∈ Finset.range n, f k) := by
    induction n with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact isAlgebraic_zero
    | succ m ih =>
      rw [Finset.sum_range_succ]
      apply ih.add
      rw [show f m = (A (u m) : ℝ)⁻¹ by simp [f]]
      exact (isAlgebraic_natCast _).inv
  change Transcendental ℚ (∑' k, f k)
  rw [← hsum.sum_add_tsum_nat_add N]
  intro h
  apply ht
  simpa only [add_sub_cancel_left] using h.sub (hp N)

/-- A tail contained in either one of the two residue classes modulo two. -/
def EventuallyOneParity (u : ℕ → ℕ) : Prop :=
  (∀ᶠ k in atTop, Even (u k)) ∨ (∀ᶠ k in atTop, Odd (u k))

theorem controls_binary_parity (main : Statement)
    {A : ℕ → ℕ} {a c e : ℝ} (H : BinaryLaw A a c e)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ)))
    (hpar : EventuallyOneParity u) :
    Transcendental ℚ (∑' k, 1 / (A (u k) : ℝ)) := by
  have hp : ∃ s : ℝ, ∀ᶠ k in atTop, e * (-1 : ℝ)^u k = s := by
    rcases hpar with h|h
    · refine ⟨e, h.mono fun k hk => ?_⟩
      rw [hk.neg_one_pow, mul_one]
    · refine ⟨-e, h.mono fun k hk => ?_⟩
      rw [hk.neg_one_pow, mul_neg_one]
  obtain ⟨s, hs⟩ := hp
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs
  let v (k : ℕ) := u (k + N)
  have hv : StrictMono v := fun _ _ h => hmono (Nat.add_lt_add_right h N)
  have he (k : ℕ) : e * (-1 : ℝ)^v k = s := hN _ (Nat.le_add_left _ _)
  have hs' : s = 1 ∨ s = -1 := by rw [← he 0]; exact H.sign_at _
  have hlim' : Tendsto (fun k => (v (k+1) : ℝ) / v k) atTop (𝓝 (r : ℝ)) := by
    have ht := hlim.comp (tendsto_add_atTop_nat N)
    simpa only [v, Function.comp_def, Nat.add_right_comm _ N 1] using ht
  apply controls_prefix A u N
  change Transcendental ℚ (∑' k, 1 / (A (v k) : ℝ))
  apply H.transfer
  simp_rw [he]
  exact controls_kernel main _ H.alg.inv (inv_pos.mpr (zero_lt_one.trans H.large))
    (inv_lt_one_of_one_lt₀ H.large) s hs' 2 (by decide) v hv (fun k => hu _) r hr hn hlim'


theorem controls_fibonacci_parity (main : Statement)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ)))
    (hpar : EventuallyOneParity u) :
    Transcendental ℚ (∑' k, 1 / (Nat.fib (u k) : ℝ)) :=
  controls_binary_parity main fibonacci_law u hmono hu r hr hn hlim hpar

theorem controls_pell_parity (main : Statement)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ)))
    (hpar : EventuallyOneParity u) :
    Transcendental ℚ (∑' k, 1 / (pell (u k) : ℝ)) :=
  controls_binary_parity main pell_law u hmono hu r hr hn hlim hpar

theorem controls_lucas_parity (main : Statement)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ)))
    (hpar : EventuallyOneParity u) :
    Transcendental ℚ (∑' k, 1 / (lucas (u k) : ℝ)) :=
  controls_binary_parity main lucas_law u hmono hu r hr hn hlim hpar

theorem controls_fibonacci (mixed : SignStatement)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / (Nat.fib (u k) : ℝ)) :=
  controls_binary mixed fibonacci_law u hmono hu r hr hn hlim

theorem controls_pell (mixed : SignStatement)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / (pell (u k) : ℝ)) :=
  controls_binary mixed pell_law u hmono hu r hr hn hlim

theorem controls_lucas (mixed : SignStatement)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / (lucas (u k) : ℝ)) :=
  controls_binary mixed lucas_law u hmono hu r hr hn hlim

end Seam
