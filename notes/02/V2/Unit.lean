module

public import V2.Slow

/-! A perturbation by the small parameter preserves units of the slow subring. -/

@[expose] public section

namespace Kepler.Moving

theorem perturb_unit {u : ℕ → ℕ} (hu : StrictMono u) {U x z : H}
    (htiny : ∀ y : H, y ∈ S u hu → |U * y| < 1)
    (hU : U ∈ S u hu) (hx : x ∈ S u hu) (hi : x⁻¹ ∈ S u hu) (hne : x ≠ 0)
    (hz : z ∈ S u hu) :
    x + U * z ∈ S u hu ∧ (x + U * z)⁻¹ ∈ S u hu ∧ x + U * z ≠ 0 := by
  have hm := (S u hu).mul_mem hz hi
  have ht := htiny _ ((S u hu).add_mem hm hm)
  rw [mul_add, ← mul_assoc] at ht
  have hl := (abs_lt.mp ht).1
  have hp : 0 < 1 + U * z * x⁻¹ := by linarith only [hl]
  have hbound : |(1 + U * z * x⁻¹)⁻¹| ≤ mk (fun _ => (1 : ℝ) + 1) := by
    rw [abs_of_pos (inv_pos.mpr hp), inv_eq_one_div]
    change (1 : H) / (1 + U * z * x⁻¹) ≤ (1 : H) + 1
    exact (div_le_iff₀ hp).mpr (by linarith only [hl])
  have hs : (1 + U * z * x⁻¹)⁻¹ ∈ S u hu :=
    mem_iff.mpr (slow_of_abs_le_const u hu hbound)
  have heq : x + U * z = (1 + U * z * x⁻¹) * x := by
    rw [add_mul, one_mul, mul_assoc (U * z), inv_mul_cancel₀ hne, mul_one]
  refine ⟨(S u hu).add_mem hx ((S u hu).mul_mem hU hz), ?_, ?_⟩
  · rw [heq, mul_inv_rev]
    exact (S u hu).mul_mem hi hs
  · rw [heq]
    exact mul_ne_zero hp.ne' hne

end Kepler.Moving
