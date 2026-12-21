module
public import SeamDigits

/-! An external statement check. The three real numbers are spelled out
without using any definitions from the proof in the conclusion. -/

@[expose] public section

theorem three_explicit_decimals :
    AlgebraicIndependent ℚ ![
      (∑' i : ℕ, ((i:ℝ) + 1) /
        (10:ℝ)^(∑ j ∈ Finset.range (i+1), (Nat.log 10 (j+1) + 1))),
      (∑' i : ℕ, ((i:ℝ) + 1)^2 /
        (10:ℝ)^(∑ j ∈ Finset.range (i+1), (Nat.log 10 ((j+1)^2) + 1))),
      (∑' i : ℕ, 1 / (10:ℝ)^(i+1).factorial)] := by
  simpa only [Seam.champernowne, Seam.besicovitch, Seam.concat,
    Seam.liouvilleConstant, Nat.zero_add, Nat.one_add, pow_one,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_succ] using
      Seam.champernowne_besicovitch_liouville

#print axioms three_explicit_decimals
#print axioms Seam.with_liouville
#print axioms Seam.polynomial_measure
#print axioms Seam.champernowne_besicovitch
#print axioms Seam.champernowne_besicovitch_liouville
