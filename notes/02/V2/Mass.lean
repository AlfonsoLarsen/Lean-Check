module

public import V2.Base
public import V2.Bounds

/-! The cost of specializing the first variable, uniformly over all conjugates. -/

@[expose] public section

open Filter
namespace Kepler.Moving

theorem exp_nat_le_pow {C : ℝ} (hC : Real.exp 1 ≤ C) (n : ℕ) :
    Real.exp (n : ℝ) ≤ C ^ n := by
  simpa only [← Real.exp_natCast_mul, mul_one] using
    (pow_le_pow_left₀ (Real.exp_pos _).le hC n)

/-- The number of terms and the subexponential coefficients together cost at most
two copies of D u(k). The powers of the specialization cost at most four more. -/
theorem mass_eval {u : ℕ → ℕ} (hu : StrictMono u) {b D L : ℕ} (hD : 0 < D)
    {E : Subfield ℝ} [NumberField E] (a : E) {C : ℝ} (hC : Real.exp 1 ≤ C)
    (ha : ∀ σ : E →ₐ[ℚ] ℂ, ‖σ a‖ ≤ C)
    (v : Fin (D * (4 * b ^ L)) → Fin (D + 1) → ℕ → E)
    (hv : ∀ i j (σ : E →ₐ[ℚ] ℂ), Slow u (mk fun k => ‖σ (v i j k)‖)) :
    ∀ᶠ k in F, ∀ σ : E →ₐ[ℚ] ℂ,
      ∑ j, ‖σ (∑ i, v i j k * ((a ^ (u k / b ^ (L + 1))) ^ b) ^ i.val)‖ ≤
        (C ^ 6) ^ (D * u k) := by
  have hC1 : 1 ≤ C := (Real.one_le_exp zero_le_one).trans hC
  have hC0 := zero_le_one.trans hC1
  let A := D * (4 * b ^ L)
  have hev : ∀ᶠ k in F, ∀ (i : Fin A) (j : Fin (D + 1)) (σ : E →ₐ[ℚ] ℂ),
      ‖σ (v i j k)‖ ≤ Real.exp (u k : ℝ) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun σ => ?_
    have h := (le_abs_self _).trans (hv i j σ 1 zero_lt_one)
    simpa only [eg, mk_le_iff, one_mul] using h
  have hcount : ∀ᶠ k in F, (D + 1) * A ≤ u k :=
    (hu.tendsto_atTop.eventually (eventually_ge_atTop _)).filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [hev, hcount] with k hk hcard
  intro σ
  let N := D * u k
  have hexp : Real.exp (u k : ℝ) ≤ C ^ N :=
    (exp_nat_le_pow hC _).trans (pow_le_pow_right₀ hC1 (Nat.le_mul_of_pos_left _ hD))
  have hcard' : (((D + 1) * A : ℕ) : ℝ) ≤ C ^ N := by
    refine (Nat.cast_le.mpr hcard).trans ?_
    exact (le_add_of_nonneg_right zero_le_one).trans ((Real.add_one_le_exp _).trans hexp)
  calc
    _ ≤ ∑ _j : Fin (D + 1), ∑ _i : Fin A, C ^ N * C ^ (4 * N) := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_sum]
      apply norm_sum_le_of_le
      intro i _
      rw [map_mul, norm_mul, ← pow_mul, ← pow_mul, map_pow, norm_pow]
      have hwidth := width_le (n := u k) i
      exact mul_le_mul ((hk i j σ).trans hexp)
        ((pow_le_pow_left₀ (norm_nonneg _) (ha σ) _).trans
          (pow_le_pow_right₀ hC1 (by simpa only [N, Nat.mul_assoc] using hwidth)))
        (by positivity) (pow_nonneg hC0 _)
    _ = (((D + 1) * A : ℕ) : ℝ) * (C ^ N * C ^ (4 * N)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, mul_assoc]
    _ ≤ C ^ N * (C ^ N * C ^ (4 * N)) :=
      mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ = (C ^ 6) ^ (D * u k) := by
      rw [← pow_add, ← pow_add, ← pow_mul]
      change C ^ (N + (N + 4 * N)) = C ^ (6 * N)
      congr 1
      omega

end Kepler.Moving
