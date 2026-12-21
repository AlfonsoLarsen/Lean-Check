module
public import Mathlib
public import Core

@[expose] public section


/-!
# From signed leading coefficients to algebraic independence

Evaluate an integer polynomial by reading the two coordinates of each exponent
vector. Choose the lexicographically largest pair, prioritizing the second
coordinate, and reverse the sign of all coefficients if needed. Finally extend
scalars from the integers to the rationals and to their algebraic closure.
-/

open Finset MvPolynomial
noncomputable section
namespace Seam

private def powersOf (v : Fin 2 →₀ ℕ) : ℕ × ℕ := (v 0, v 1)

private def pairIndex (r : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![r.1, r.2]

private lemma pairIndex_powersOf (v : Fin 2 →₀ ℕ) :
    pairIndex (powersOf v) = v := by
  apply Finsupp.equivFunOnFinite.injective
  rw [pairIndex, Equiv.apply_symm_apply]
  funext i
  fin_cases i <;> rfl

private lemma powersOf_injective : Function.Injective powersOf :=
  Function.LeftInverse.injective (g := pairIndex) pairIndex_powersOf

private lemma leading_pair {s : Finset (ℕ × ℕ)} (hs : s.Nonempty) :
    ∃ t ∈ s, ∀ r ∈ s, Before r t := by
  obtain ⟨u, hu, hmax⟩ := s.exists_max_image Prod.snd hs
  let a := s.filter (fun r => r.2 = u.2)
  have ha : a.Nonempty := ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨t, ht, htop⟩ := a.exists_max_image Prod.fst ha
  obtain ⟨hts, hte⟩ := mem_filter.mp ht
  refine ⟨t, hts, fun r hr => ?_⟩
  rw [Before, Prod.lex_def]
  change r.2 < t.2 ∨ r.2 = t.2 ∧ r.1 ≤ t.1
  rw [hte]
  rcases lt_or_eq_of_le (hmax r hr) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, htop r (mem_filter.mpr ⟨hr, h⟩)⟩

private lemma pair_eval (x y : ℝ) (P : MvPolynomial (Fin 2) ℤ) :
    aeval ![x,y] P =
      ∑ r ∈ P.support.image powersOf,
        (P.coeff (pairIndex r) : ℝ) * (x ^ r.1 * y ^ r.2) := by
  rw [Finset.sum_image powersOf_injective.injOn]
  conv_lhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    pairIndex_powersOf, algebraMap_int_eq]
  rfl

/-- A nonvanishing test on sign-normalized integer supports suffices for
algebraic independence over the rationals. -/
theorem to_indep (x y : ℝ)
    (h : ∀ (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℤ) (t : ℕ × ℕ),
      t ∈ s → (∀ r ∈ s, Before r t) → 0 < p t * (-1 : ℤ)^(degree t) →
      (∑ r ∈ s, (p r : ℝ) * (x ^ r.1 * y ^ r.2)) ≠ 0) :
    AlgebraicIndependent ℚ ![x,y] := by
  classical
  have : Algebra.IsAlgebraic ℤ ℚ :=
    ⟨fun z => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℚ).mpr (.of_finite ℚ z)⟩
  apply AlgebraicIndependent.extendScalars (R := ℤ)
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  let s := P.support.image powersOf
  let p := fun r => P.coeff (pairIndex r)
  obtain ⟨t, ht, htop⟩ := leading_pair
    ((MvPolynomial.support_nonempty.mpr hne).image powersOf)
  have hpt : p t ≠ 0 := by
    obtain ⟨v, hv, hv'⟩ := mem_image.mp ht
    rw [← hv']
    dsimp only [p]
    rw [pairIndex_powersOf]
    exact MvPolynomial.mem_support_iff.mp hv
  have hz : (∑ r ∈ s, (p r : ℝ) * (x ^ r.1 * y ^ r.2)) = 0 :=
    (pair_eval x y P).symm.trans hP
  have hs : p t * (-1 : ℤ)^(degree t) ≠ 0 :=
    mul_ne_zero hpt (pow_ne_zero _ (by decide))
  rcases lt_or_gt_of_ne hs with hn | hp
  · apply h s (fun r => -p r) t ht htop
    · rwa [neg_mul, neg_pos]
    · simp only [Int.cast_neg, neg_mul, sum_neg_distrib, hz, neg_zero]
  · exact h s p t ht htop hp hz

/-- The same test allows arbitrary real algebraic coefficients. -/
theorem to_indep_algebraic (x y : ℝ)
    (h : ∀ (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℤ) (t : ℕ × ℕ),
      t ∈ s → (∀ r ∈ s, Before r t) → 0 < p t * (-1 : ℤ)^(degree t) →
      (∑ r ∈ s, (p r : ℝ) * (x ^ r.1 * y ^ r.2)) ≠ 0) :
    AlgebraicIndependent (algebraicClosure ℚ ℝ) ![x,y] :=
  (to_indep x y h).algebraicClosure

end Seam

#print axioms Seam.to_indep
#print axioms Seam.to_indep_algebraic

