module
public import SeamDigits

/-! External checks for Theorems 1 and 3. No project definitions occur in
the statements. The proofs only unfold the two concatenations, adjust
casts and indices, and use the conclusions from the tagged project. -/
@[expose] public section

open Finset

theorem measure_explicit :
    ∀ s : Finset (ℕ × ℕ), ∃ K : ℕ, ∀ (H : ℕ) (p : ℕ × ℕ → ℤ),
      (∀ r ∈ s, (p r).natAbs ≤ 10^H) → (∃ r ∈ s, p r ≠ 0) →
      1 / (10:ℝ)^(K * (H+1)) ≤
        |∑ r ∈ s, (p r : ℝ) * (
          (∑' i : ℕ, ((i:ℝ) + 1) /
            (10:ℝ)^(∑ j ∈ range (i+1), (Nat.log 10 (j+1) + 1))) ^ r.1 *
          (∑' i : ℕ, ((i:ℝ) + 1)^2 /
            (10:ℝ)^(∑ j ∈ range (i+1), (Nat.log 10 ((j+1)^2) + 1))) ^ r.2)| := by
  simpa only [Seam.PolyBound, Seam.champernowne, Seam.besicovitch, Seam.concat,
    Nat.zero_add, Nat.one_add, pow_one, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    Nat.cast_succ] using Seam.polynomial_measure

theorem triple_explicit (z : ℝ) (hz : Liouville z) :
    AlgebraicIndependent (algebraicClosure ℚ ℝ) ![
      (∑' i : ℕ, ((i:ℝ) + 1) /
        (10:ℝ)^(∑ j ∈ range (i+1), (Nat.log 10 (j+1) + 1))),
      (∑' i : ℕ, ((i:ℝ) + 1)^2 /
        (10:ℝ)^(∑ j ∈ range (i+1), (Nat.log 10 ((j+1)^2) + 1))), z] := by
  simpa only [Seam.champernowne, Seam.besicovitch, Seam.concat,
    Nat.zero_add, Nat.one_add, pow_one, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    Nat.cast_succ] using Seam.with_liouville_over_algebraic z hz

#print axioms measure_explicit
#print axioms triple_explicit
