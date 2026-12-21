module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.NumberTheory.NumberField.Basic

/-! # Cota uniforme de la evaluación en los encajes complejos -/

@[expose] public section

namespace Kepler.Fib

/-- Una constante para todos los conjugados del auxiliar. Se puede tomar
uno más la suma de las normas de los coeficientes en todos los encajes. -/
theorem eval_conjugates {K : Type} [Field K] [NumberField K] {m D : ℕ}
    (P : Fin m → Fin (D + 1) → K) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (σ : K →ₐ[ℚ] ℂ) (x y : K) (X Y : ℝ),
      1 ≤ X → 1 ≤ Y → ‖σ x‖ ≤ X → ‖σ y‖ ≤ Y →
      ‖σ (∑ i, ∑ j, P i j * x ^ i.val * y ^ j.val)‖ ≤ A * X ^ m * Y ^ D := by
  classical
  let mass (σ : K →ₐ[ℚ] ℂ) : ℝ := ∑ i, ∑ j, ‖σ (P i j)‖
  have hmass (σ : K →ₐ[ℚ] ℂ) : 0 ≤ mass σ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨1 + ∑ τ, mass τ, le_add_of_nonneg_right (Finset.sum_nonneg fun τ _ ↦ hmass τ), ?_⟩
  intro σ x y X Y hX hY hx hy
  have X₀ := zero_le_one.trans hX
  have Y₀ := zero_le_one.trans hY
  have hA : mass σ ≤ 1 + ∑ τ, mass τ :=
    (Finset.single_le_sum (f := mass) (fun τ _ ↦ hmass τ) (Finset.mem_univ σ)).trans
      (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ mass σ * X ^ m * Y ^ D := by
      simp only [map_sum, map_mul, map_pow, mass, Finset.sum_mul]
      refine norm_sum_le_of_le _ fun i _ ↦ norm_sum_le_of_le _ fun j _ ↦ ?_
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      have hxi : ‖σ x‖ ^ i.val ≤ X ^ m :=
        (pow_le_pow_left₀ (norm_nonneg _) hx _).trans (pow_le_pow_right₀ hX i.isLt.le)
      have hyj : ‖σ y‖ ^ j.val ≤ Y ^ D :=
        (pow_le_pow_left₀ (norm_nonneg _) hy _).trans (pow_le_pow_right₀ hY j.is_le)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hxi (norm_nonneg _)) hyj
        (pow_nonneg (norm_nonneg _) _) (mul_nonneg (norm_nonneg _) (pow_nonneg X₀ _))
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA (pow_nonneg X₀ _)) (pow_nonneg Y₀ _)

end Kepler.Fib
