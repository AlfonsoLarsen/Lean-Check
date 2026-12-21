module
public import Mathlib

@[expose] public section


/-! Local control of the effect of a rational approximation in the last variable. -/
namespace Seam

theorem local_lip (x y z : ℝ) (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → Polynomial ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t-z| < ε →
      |(∑ r ∈ s, ((Polynomial.aeval t) (p r) : ℝ) * (x^r.1*y^r.2)) -
        (∑ r ∈ s, ((Polynomial.aeval z) (p r) : ℝ) * (x^r.1*y^r.2))| ≤ C * |t-z| := by
  let F := fun t : ℝ => ∑ r ∈ s, ((Polynomial.aeval t) (p r) : ℝ) * (x^r.1*y^r.2)
  have hd : DifferentiableAt ℝ F z := by
    exact DifferentiableAt.fun_sum (A := fun r : ℕ × ℕ => fun t : ℝ =>
      ((Polynomial.aeval t) (p r) : ℝ) * (x^r.1*y^r.2))
      (fun r _ => (p r).differentiableAt_aeval.mul_const _)
  obtain ⟨C,hC⟩ := hd.isBigO_sub.bound
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp hC
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ε, hε, ?_⟩
  intro t ht
  have hb := h (y := t) (by rwa [Real.dist_eq])
  simp only [Real.norm_eq_abs] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (abs_nonneg _))

end Seam

#print axioms Seam.local_lip
