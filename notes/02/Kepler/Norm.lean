module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-! Separation by the algebraic norm in a fixed number field. -/

@[expose] public section

namespace Kepler.Fib

/-- The norm of a nonzero algebraic integer is a nonzero rational integer. -/
theorem norm_ge_one {K : Type} [Field K] [NumberField K] (x : K)
    (hi : IsIntegral ℤ x) (hx : x ≠ 0) : 1 ≤ |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hi)
  have hn0 : n ≠ 0 := by
    intro h
    apply (Algebra.norm_ne_zero_iff.mpr hx : Algebra.norm ℚ x ≠ 0)
    rw [← hn, h, map_zero]
  rw [← hn, eq_intCast, Rat.cast_intCast, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hn0

open Finset

/-- Isolate the chosen real inclusion in the product of the conjugates of x.
Exactly [K : ℚ] - 1 factors remain to be bounded. -/
theorem liouville_norm_pred {K : Subfield ℝ} [NumberField K] (x : K)
    (hi : IsIntegral ℤ x) (hx : x ≠ 0) {R : ℝ}
    (hσ : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ R) :
    1 ≤ |(x : ℝ)| * R ^ (Module.finrank ℚ K - 1) := by
  classical
  let ι : K →ₐ[ℚ] ℂ := (Complex.ofRealHom.comp K.subtype).toRatAlgHom
  have hι : ‖ι x‖ = |(x : ℝ)| := by
    change ‖((x : ℝ) : ℂ)‖ = |(x : ℝ)|
    rw [Complex.norm_real, Real.norm_eq_abs]
  calc
    1 ≤ |((Algebra.norm ℚ x : ℚ) : ℝ)| := norm_ge_one x hi hx
    _ = ‖∏ σ : K →ₐ[ℚ] ℂ, σ x‖ := by
      rw [← Algebra.norm_eq_prod_embeddings, eq_ratCast, Complex.norm_ratCast]
    _ = |(x : ℝ)| * ∏ σ ∈ univ.erase ι, ‖σ x‖ := by
      rw [← mul_prod_erase univ (fun σ : K →ₐ[ℚ] ℂ ↦ σ x) (mem_univ ι),
        Complex.norm_mul, Complex.norm_prod, hι]
    _ ≤ |(x : ℝ)| * ∏ _σ ∈ univ.erase ι, R :=
      mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun σ _ ↦ hσ σ)) (abs_nonneg _)
    _ = |(x : ℝ)| * R ^ (Module.finrank ℚ K - 1) := by
      rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, AlgHom.card]

/-- A convenient estimate with exponent equal to the degree of the fixed field. -/
theorem liouville_norm {K : Subfield ℝ} [NumberField K] (x : K)
    (hi : IsIntegral ℤ x) (hx : x ≠ 0) {R : ℝ} (hR : 1 ≤ R)
    (hσ : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ R) :
    1 ≤ |(x : ℝ)| * R ^ (Module.finrank ℚ K) :=
  (liouville_norm_pred x hi hx hσ).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.sub_le _ _)) (abs_nonneg _))

end Kepler.Fib
