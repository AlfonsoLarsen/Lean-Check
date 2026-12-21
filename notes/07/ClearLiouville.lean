module
public import Mathlib

@[expose] public section


open Finset Polynomial
noncomputable section
namespace Seam

/-- One common power of the denominator clears the whole finite family.
The bound and the construction also work for the zero polynomial. -/
theorem clear_poly (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → Polynomial ℤ) :
    ∃ d : ℕ, ∀ (a : ℤ) (b : ℕ), 0 < b → ∃ P : ℕ × ℕ → ℤ, ∀ r ∈ s,
      (P r : ℝ) = (b : ℝ)^d * ((Polynomial.aeval ((a:ℝ) / b)) (p r) : ℝ) := by
  let d := s.sup (fun r => (p r).natDegree)
  refine ⟨d, ?_⟩
  intro a b hb
  refine ⟨fun r => ∑ i ∈ range ((p r).natDegree + 1),
    (p r).coeff i * a^i * (b:ℤ)^(d-i), ?_⟩
  intro r hr
  have hd : (p r).natDegree ≤ d := Finset.le_sup (f := fun r => (p r).natDegree) hr
  rw [Int.cast_sum, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hid : i ≤ d := (Nat.le_of_lt_succ (mem_range.mp hi)).trans hd
  rw [zsmul_eq_mul, div_pow, div_eq_mul_inv]
  push_cast
  rw [pow_sub₀ (b:ℝ) (by positivity) hid]
  ring

end Seam

#print axioms Seam.clear_poly
