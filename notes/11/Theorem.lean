module
public import Normal
public import Leading
public import Independence

@[expose] public section

/-!
# Algebraic independence of the digit-concatenation constants of the integer powers

The two parts of Theorem 1, with arbitrary finite positive powers for the
measure and the entire infinite family for algebraic independence.
See https://doi.org/10.5281/zenodo.25543169.
-/

open Finset
noncomputable section
namespace PowerSeam

theorem polynomial_measure (S : Finset ℕ) (hs : ∀ n ∈ S, 0 < n) : Measure S :=
  to_bound S (leading_estimate S hs)

/-- Uniform real height bound. Both S and d are fixed before K is chosen.
This also includes the empty set of variables and degree zero. -/
theorem integer_powers_measure (S : Finset ℕ) (hs : ∀ n ∈ S, 0 < n) (d : ℕ) :
    ∃ K : ℕ, ∀ H : ℝ, 0 ≤ H → ∀ P : MvPolynomial (↥S) ℤ, P ≠ 0 →
      P.totalDegree ≤ d → (∀ v, |(P.coeff v : ℝ)| ≤ (10:ℝ)^H) →
      (10:ℝ)^(-((K:ℝ)*(H+1))) ≤ |MvPolynomial.aeval (fun i : ↥S => digits i.val) P| :=
  real_measure S (polynomial_measure S hs) d

/-- All positive powers at once. Index m concatenates the (m+1)-st powers. -/
theorem integer_powers_independent : AlgebraicIndependent ℚ Seam.concat := by
  apply independent_of_nonvanish
  intro S s p hs supp hne
  obtain ⟨K,hK⟩ := polynomial_measure S hs s supp
  let H := s.sup (fun e => (p e).natAbs)
  have hp (r : ℕ → ℕ) (hr : r ∈ s) : (p r).natAbs ≤ 10^H := by
    have hr' : (p r).natAbs ≤ H := Finset.le_sup (f := fun e => (p e).natAbs) hr
    exact hr'.trans (Nat.lt_pow_self (a := 10) (by decide)).le
  exact abs_pos.mp (lt_of_lt_of_le (by positivity) (hK H p hp hne))

end PowerSeam
end

#print axioms PowerSeam.integer_powers_independent
#print axioms PowerSeam.integer_powers_measure
