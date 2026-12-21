module
public import Fast

@[expose] public section


/-! # Uniform substitution error for bounded-height polynomials -/

open Filter Finset
noncomputable section
namespace Seam

/-- All coefficients may vary with N. The support is fixed independently
of N, and a single extra power of 10^(scale N) pays for their height. -/
theorem uniform_small (x y : ℝ) (X Y : ℕ → ℝ)
    (hx : Small (fun N => x - X N)) (hy : Small (fun N => y - Y N))
    (s : Finset (ℕ × ℕ)) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ × ℕ → ℤ, (∀ r ∈ s, (p r).natAbs ≤ 10^scale N) →
      |(∑ r ∈ s, (p r : ℝ) * (x ^ r.1 * y ^ r.2)) -
        ∑ r ∈ s, (p r : ℝ) * (X N ^ r.1 * Y N ^ r.2)| ≤
        1 / (10:ℝ)^(M * scale N) := by
  filter_upwards [monomial_errors x y X Y hx hy s (M + 1)] with N hN
  intro p hp
  let err (r : ℕ × ℕ) := x ^ r.1 * y ^ r.2 - X N ^ r.1 * Y N ^ r.2
  have hs : (∑ r ∈ s, |err r|) ≤ 1 / (10 : ℝ)^((M+1) * scale N) :=
    (le_abs_self _).trans hN
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ s).trans ?_
  calc
    _ ≤ (10 : ℝ)^scale N * (∑ r ∈ s, |err r|) := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro r hr
      rw [← mul_sub, abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hp r hr
    _ ≤ (10 : ℝ)^scale N * (1 / 10^((M+1) * scale N)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      rw [add_mul, one_mul, pow_add]
      field_simp

end Seam

#print axioms Seam.uniform_small
