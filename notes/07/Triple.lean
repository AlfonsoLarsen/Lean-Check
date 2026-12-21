module
public import Mathlib
public import Core

@[expose] public section


/-!
# Polynomial coefficients for three-variable algebraic independence

Regroup integer polynomials by the exponents of the first two variables.
The remaining univariate polynomials are evaluated at the third number.
-/

open Finset MvPolynomial
noncomputable section
namespace Seam

private abbrev TriPoly := MvPolynomial (Fin 3) ℤ
private abbrev TwoPoly := MvPolynomial (Fin 2) (Polynomial ℤ)

private def regroup : TriPoly →+* TwoPoly :=
  (aeval ![X 0, X 1, C Polynomial.X]).toRingHom

private def evalGrouped {R : Type} [CommRing R] (x y z : R) :
    TwoPoly →+* R :=
  MvPolynomial.eval₂Hom (Polynomial.aeval z).toRingHom ![x,y]

private lemma regroup_apply {R : Type} [CommRing R] (x y z : R) :
    (evalGrouped x y z).comp regroup =
      (aeval (R := ℤ) ![x,y,z]).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro n
    exact DFunLike.congr_fun (RingHom.ext_int
      (((evalGrouped x y z).comp regroup).comp C)
      ((aeval (R := ℤ) ![x,y,z]).toRingHom.comp C)) n
  · intro i
    fin_cases i <;> simp [regroup, evalGrouped]

private lemma ungroup : (evalGrouped (X 0 : TriPoly) (X 1) (X 2)).comp regroup =
    RingHom.id TriPoly := by
  rw [regroup_apply]
  apply MvPolynomial.ringHom_ext
  · intro n
    exact DFunLike.congr_fun (RingHom.ext_int
      ((aeval (R := ℤ) ![(X 0 : TriPoly), X 1, X 2]).toRingHom.comp C)
      ((RingHom.id TriPoly).comp C)) n
  · intro i
    fin_cases i <;> simp

private lemma regroup_ne_zero {P : TriPoly} (hP : P ≠ 0) : regroup P ≠ 0 := by
  intro h
  have h' := DFunLike.congr_fun ungroup P
  rw [RingHom.comp_apply, h, map_zero, RingHom.id_apply] at h'
  exact hP h'.symm

private def expPair (v : Fin 2 →₀ ℕ) : ℕ × ℕ := (v 0, v 1)

private def pairVars (r : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![r.1, r.2]

private lemma pairVars_expPair (v : Fin 2 →₀ ℕ) :
    pairVars (expPair v) = v := by
  apply Finsupp.equivFunOnFinite.injective
  rw [pairVars, Equiv.apply_symm_apply]
  funext i
  fin_cases i <;> rfl

private lemma expPair_injective : Function.Injective expPair :=
  Function.LeftInverse.injective (g := pairVars) pairVars_expPair

private lemma evalGrouped_sum (x y z : ℝ) (Q : TwoPoly) :
    evalGrouped x y z Q =
      ∑ r ∈ Q.support.image expPair,
        Polynomial.aeval z (Q.coeff (pairVars r)) * (x ^ r.1 * y ^ r.2) := by
  rw [Finset.sum_image expPair_injective.injOn]
  conv_lhs => rw [Q.as_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [evalGrouped, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_two, pairVars_expPair]
  rfl

/-- Nonvanishing with polynomial coefficients evaluated at the third number
implies algebraic independence of the triple. -/
theorem to_triple (x y z : ℝ)
    (h : ∀ (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → Polynomial ℤ),
      (∃ r ∈ s, p r ≠ 0) →
      (∑ r ∈ s, (Polynomial.aeval z (p r) : ℝ) * (x^r.1 * y^r.2)) ≠ 0) :
    AlgebraicIndependent ℚ ![x,y,z] := by
  classical
  have : Algebra.IsAlgebraic ℤ ℚ :=
    ⟨fun w => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℚ).mpr (.of_finite ℚ w)⟩
  apply AlgebraicIndependent.extendScalars (R := ℤ)
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  let Q := regroup P
  obtain ⟨v,hv⟩ := MvPolynomial.support_nonempty.mpr (regroup_ne_zero hne)
  have hw : ∃ r ∈ Q.support.image expPair, Q.coeff (pairVars r) ≠ 0 := by
    refine ⟨expPair v, mem_image_of_mem _ hv, ?_⟩
    rw [pairVars_expPair]
    exact MvPolynomial.mem_support_iff.mp hv
  apply h (Q.support.image expPair) (fun r => Q.coeff (pairVars r)) hw
  rw [← evalGrouped_sum]
  exact (DFunLike.congr_fun (regroup_apply x y z) P).trans hP

/-- The same test works over the field of real algebraic numbers. -/
theorem to_triple_algebraic (x y z : ℝ)
    (h : ∀ (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → Polynomial ℤ),
      (∃ r ∈ s, p r ≠ 0) →
      (∑ r ∈ s, (Polynomial.aeval z (p r) : ℝ) * (x^r.1 * y^r.2)) ≠ 0) :
    AlgebraicIndependent (algebraicClosure ℚ ℝ) ![x,y,z] :=
  (to_triple x y z h).algebraicClosure

end Seam

#print axioms Seam.to_triple
#print axioms Seam.to_triple_algebraic
