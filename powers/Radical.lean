module
public import Mathlib

@[expose] public section

/-! # The decimal radical basis (Sections 3 and 7)

The degree of X^D - 10 is certified over the rationals by Eisenstein at 2.
The numerical equality in the projection lemma is in the real numbers.
-/

noncomputable section
namespace PowerSeam
open Polynomial

theorem decimal_irreducible (D : ℕ) (hD : 0 < D) :
    Irreducible ((X : ℚ[X]) ^ D - C 10) := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hp : P.IsPrime := (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  have hm := monic_X_pow_sub_C (10 : ℤ) hD.ne'
  have he : ((X : ℤ[X]) ^ D - C 10).IsEisensteinAt P := by
    apply hm.isEisensteinAt_of_mem_of_notMem hp.ne_top
    · intro n hn
      rw [natDegree_X_pow_sub_C] at hn
      rw [coeff_sub, coeff_X_pow, coeff_C]
      unfold P
      rw [Ideal.mem_span_singleton]
      by_cases hz : n = 0
      · subst n
        norm_num [Ne.symm hD.ne']
      · simp [hn.ne, hz]
    · unfold P
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, coeff_C]
      norm_num [Ne.symm hD.ne']
  have hir := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
    (he.irreducible hp hm.isPrimitive (by rw [natDegree_X_pow_sub_C]; exact hD))
  simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, Int.coe_castRingHom,
    Int.cast_ofNat] using hir

theorem radical_basis {D : ℕ} (hD : 0 < D) {x : ℝ} (hx : x^D = 10) :
    LinearIndependent ℚ (fun i : Fin D => x ^ i.val) := by
  have hroot : Polynomial.aeval x ((X : ℚ[X])^D - C 10) = 0 := by
    simp [hx]
  have hmin := minpoly.eq_of_irreducible_of_monic
    (decimal_irreducible D hD) hroot (monic_X_pow_sub_C _ hD.ne')
  have hd : (minpoly ℚ x).natDegree = D := by
    rw [← hmin, natDegree_X_pow_sub_C]
  have h := linearIndependent_pow (K := ℚ) x
  rw [hd] at h
  exact h

/-- Project one real equality onto all rational coordinates. -/
theorem radical_projection {D : ℕ} (hD : 0 < D) {x : ℝ} (hx : x^D = 10)
    (u v : Fin D → ℚ)
    (h : (∑ i : Fin D, (u i : ℝ) * x^i.val) = ∑ i : Fin D, (v i : ℝ) * x^i.val) :
    ∀ i, u i = v i := by
  have hz : (∑ i : Fin D, (u i - v i) • (x^i.val)) = 0 := by
    simp only [Rat.smul_def, Rat.cast_sub, sub_mul,
      Finset.sum_sub_distrib, h, sub_self]
  intro i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (radical_basis hD hx)
    (fun i => u i - v i) hz i)

end PowerSeam
end

#print axioms PowerSeam.decimal_irreducible
#print axioms PowerSeam.radical_basis
#print axioms PowerSeam.radical_projection
