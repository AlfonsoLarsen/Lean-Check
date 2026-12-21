module

public import Kepler.Tail
public import Kepler.Denom
public import Kepler.Clear
public import Kepler.Indices
public import Kepler.Binet

/-! Integridad del parámetro de Binet y de la cola normalizada. -/

@[expose] public section

namespace Kepler.Fib

/-- A fixed denominator for s/w and w⁻¹, times the denominator of the prefix,
clears the normalized tail for every k. -/
theorem tail_clear {K : Type} [Field K] [NumberField K] (s w : K) :
    ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ,
      IsIntegral ℤ (((d * prefixDen idx k : ℕ) : K) * tailK s w k) := by
  obtain ⟨d, hd, h⟩ := clear_finite (fun i : Bool => if i then s / w else w⁻¹)
  have hs : IsIntegral ℤ ((d : K) * (s / w)) := h true
  have hw : IsIntegral ℤ ((d : K) * w⁻¹) := h false
  have hu : ∀ k, 0 < idx k := fun k => Nat.lt_of_lt_of_le (by decide) (idx_ge_two k)
  refine ⟨d, hd, fun k => ?_⟩
  have heq : (((d * prefixDen idx k : ℕ) : K) * tailK s w k) =
      ((d : K) * (s / w)) * (prefixDen idx k : K) -
      ((d : K) * w⁻¹) * (prefixNum idx k : K) := by
    rw [← prefixDen_clear (K := K) hu k, Nat.cast_mul, tailK]
    simp only [div_eq_mul_inv]
    ring
  rw [heq]
  exact (hs.mul (isIntegral_natCast _)).sub (hw.mul (isIntegral_natCast _))

open Polynomial in
/-- The real parameter of the reciprocal Binet formula satisfies X² + X − 1 = 0. -/
theorem t_integral {K : Subfield ℝ} (a : K) (ha : (a : ℝ) = t) : IsIntegral ℤ a := by
  refine ⟨X ^ 2 + (X - C (1 : ℤ)), monic_X_pow_add ?_, ?_⟩
  · rw [degree_X_sub_C]
    norm_num
  · rw [eval₂_add, eval₂_X_pow, eval₂_sub, eval₂_X, eval₂_C, map_one]
    apply Subtype.ext
    change (a : ℝ) ^ 2 + ((a : ℝ) - 1) = 0
    rw [ha, t, Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq]
    ring

end Kepler.Fib
