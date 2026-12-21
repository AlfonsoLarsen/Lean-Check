module
public import Rows.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
Fibonacci specialization of the common-base product.
The positive row indices are parametrized by `i + 1`.
-/

@[expose] public section
namespace RowAI
noncomputable section

/-- The common base for the squared Fibonacci ratios at multiples of twelve. -/
def fibQ : ℂ := ((Real.goldenRatio⁻¹ ^ 24 : ℝ) : ℂ)

theorem fibQ_alg : IsAlgebraic ℚ fibQ := by
  have h5 : IsAlgebraic ℚ (Real.sqrt 5) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    simpa using (isAlgebraic_natCast (R := ℚ) (A := ℝ) 5)
  have h2 : IsAlgebraic ℚ (2 : ℝ) := by
    simpa using (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)
  have hφ : IsAlgebraic ℚ Real.goldenRatio := by
    rw [Real.goldenRatio, div_eq_mul_inv]
    exact (isAlgebraic_one.add h5).mul h2.inv
  exact IsAlgebraic.algebraMap (A := ℂ) (hφ.inv.pow 24)

theorem fibQ_ne : fibQ ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero Real.goldenRatio_ne_zero))

theorem fibQ_norm : ‖fibQ‖ < 1 := by
  have ht := inv_pos.mpr Real.goldenRatio_pos
  rw [fibQ, Complex.norm_of_nonneg (pow_nonneg ht.le _)]
  exact pow_lt_one₀ ht.le (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio) (by decide)

/-- Even exponents remove the sign of the small root in Binet's formula. -/
private theorem fib_sq_real (n : ℕ) :
    (Nat.fib (12 * n) : ℝ) ^ 2 =
      (1 - (Real.goldenRatio⁻¹ ^ 24) ^ n) ^ 2 /
        (Real.sqrt 5 ^ 2 * (Real.goldenRatio⁻¹ ^ 24) ^ n) := by
  have hev : Even (12 * n) := (show Even 12 from ⟨6, rfl⟩).mul_right n
  have hψ : Real.goldenConj ^ (12 * n) = (Real.goldenRatio ^ (12 * n))⁻¹ := by
    rw [← inv_pow, Real.inv_goldenRatio, hev.neg_pow]
  have hq : (Real.goldenRatio⁻¹ ^ 24) ^ n = ((Real.goldenRatio ^ (12 * n))⁻¹) ^ 2 := by
    rw [← pow_mul, inv_pow, inv_pow, ← pow_mul, show 24 * n = 12 * n * 2 by omega]
  rw [Real.coe_fib_eq, hψ, hq]
  have aux (x c : ℝ) (hx : x ≠ 0) (hc : c ≠ 0) :
      ((x - x⁻¹) / c) ^ 2 = (1 - x⁻¹ ^ 2) ^ 2 / (c ^ 2 * x⁻¹ ^ 2) := by
    field_simp
  exact aux _ _ (pow_ne_zero _ Real.goldenRatio_ne_zero) (by positivity)

theorem fib_sq (n : ℕ) :
    (Nat.fib (12 * n) : ℂ) ^ 2 =
      (1 - fibQ ^ n) ^ 2 / ((Real.sqrt 5 : ℂ) ^ 2 * fibQ ^ n) := by
  have h := congrArg Complex.ofReal (fib_sq_real n)
  simpa only [Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one, fibQ] using h

private theorem factor_of_sq (x z c : ℂ) (hx : x ≠ 0)
    (hc : c ≠ 0) (hz1 : 1 - z ≠ 0) :
    (1 - z/x) * (1 - x*z) / (1 - z)^2 =
      1 - ((1 - x)^2 / (c^2*x)) / ((1 - z)^2 / (c^2*z)) := by
  field_simp
  ring

/-- Equality at each column, before passing to the product. -/
theorem fib_factor {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    rowMask fibQ i (fibQ ^ j) =
      1 - (Nat.fib (12 * i) : ℂ)^2 / (Nat.fib (12 * i * j) : ℂ)^2 := by
  have hlt : ‖(fibQ ^ j) ^ i‖ < 1 := by
    rw [norm_pow, norm_pow]
    exact pow_lt_one₀ (by positivity)
      (pow_lt_one₀ (norm_nonneg _) fibQ_norm hj.ne') hi.ne'
  have hz1 : 1 - (fibQ ^ j)^i ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    rw [← h, norm_one] at hlt
    exact (lt_irrefl _ hlt)
  rw [rowMask, div_pow, mul_pow, Nat.mul_assoc, fib_sq, fib_sq,
    Nat.mul_comm i j, pow_mul]
  exact factor_of_sq _ _ _ (pow_ne_zero _ fibQ_ne)
    (Complex.ofReal_ne_zero.mpr (by positivity)) hz1

/-- One infinite product at fixed positive index `i`, with column support `u`. -/
def fibRow (u : ℕ → ℕ) (i : ℕ) : ℂ :=
  ∏' k, (1 - (Nat.fib (12 * i) : ℂ)^2 / (Nat.fib (12 * i * u k) : ℂ)^2)

theorem rowValue_fibQ (u : ℕ → ℕ) (hp : ∀ k, 2 ≤ u k) {i : ℕ} (hi : 0 < i) :
    rowValue fibQ u i = fibRow u i := by
  apply tprod_congr
  intro k
  exact fib_factor hi (lt_of_lt_of_le (by decide : 0 < 2) (hp k))

/-- Transport joint independence of the rational masks to the Fibonacci rows. -/
theorem fibRows_of_masks (u : ℕ → ℕ) (hp : ∀ k, 2 ≤ u k)
    (h : AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i : ℕ => rowValue fibQ u (i + 1))) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i : ℕ => fibRow u (i + 1)) := by
  have he : (fun i : ℕ => rowValue fibQ u (i + 1)) = (fun i : ℕ => fibRow u (i + 1)) :=
    funext fun i => rowValue_fibQ u hp (Nat.succ_pos i)
  rwa [he] at h

end
end RowAI

