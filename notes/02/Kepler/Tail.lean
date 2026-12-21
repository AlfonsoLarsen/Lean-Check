module

public import Kepler.Binet
public import Kepler.Indices
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Order

/-! A uniform archimedean bound on all conjugates of the normalized tails. -/

@[expose] public section

namespace Kepler.Fib

/-- Subtract the first k reciprocal Fibonacci terms in K, then divide by w. -/
noncomputable def tailK {K : Type} [Field K] (s w : K) (k : ℕ) : K :=
  (s - ∑ i ∈ Finset.range k, 1 / (Nat.fib (idx i) : K)) / w

/-- One constant works for every index and every complex embedding of the fixed field. -/
theorem tail_conjugates {K : Type} [Field K] [NumberField K] (s w a : K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ : K →ₐ[ℚ] ℂ) (k : ℕ),
      ‖σ (tailK s w k)‖ ≤ C ∧ ‖σ a‖ ≤ C := by
  let S := ∑' i, 1 / (Nat.fib (idx i) : ℝ)
  let B (σ : K →ₐ[ℚ] ℂ) := max ((‖σ s‖ + S) * ‖σ (w⁻¹)‖) ‖σ a‖
  obtain ⟨b, hb⟩ := Finite.bddAbove_range B
  refine ⟨max 1 b, le_max_left _ _, fun σ k => ?_⟩
  have hB : B σ ≤ max 1 b := (hb (Set.mem_range_self σ)).trans (le_max_right _ _)
  have hp : ‖σ (∑ i ∈ Finset.range k, 1 / (Nat.fib (idx i) : K))‖ ≤ S := by
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    simp only [map_div₀, map_natCast, map_one, norm_div, norm_one, Complex.norm_natCast]
    exact (series_summable idx_strictMono).sum_le_tsum _ (fun i _ => by positivity)
  refine ⟨?_, (le_max_right _ _).trans hB⟩
  rw [tailK, div_eq_mul_inv, map_mul, norm_mul, map_sub]
  refine le_trans ?_ ((le_max_left _ _).trans hB)
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add_right hp _))
    (norm_nonneg _)

end Kepler.Fib
