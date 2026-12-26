module
public import PolySeam.Base

@[expose] public section

/-! # From finite lists of monomials to algebraic independence -/

noncomputable section
namespace PolySeam
open Finset MvPolynomial

/-- One representative of a commutative monomial as a word. -/
private def monomialWord {ι : Type*} (v : ι →₀ ℕ) : List ι := v.toMultiset.toList

private theorem monomialWord_prod {ι : Type*} (x : ι → ℝ) (v : ι →₀ ℕ) :
    ((monomialWord v).map x).prod = v.prod (fun i n => x i ^ n) := by
  rw [monomialWord, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index pow_zero pow_add]

private def integralCoeff (D : ℕ) (q : ℚ) : ℤ := ((D / q.den : ℕ) : ℤ) * q.num

private theorem integralCoeff_eq {D : ℕ} {q : ℚ} (h : q.den ∣ D) :
    (integralCoeff D q : ℚ) = (D : ℚ) * q := by
  rw [integralCoeff, Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num, ← mul_assoc,
    ← Nat.cast_mul, Nat.div_mul_cancel h]

private theorem integralCoeff_real {D : ℕ} {q : ℚ} (h : q.den ∣ D) :
    (integralCoeff D q : ℝ) = (D : ℝ) * algebraMap ℚ ℝ q := by
  have he := congrArg (algebraMap ℚ ℝ) (integralCoeff_eq h)
  rw [map_mul, map_intCast, map_natCast] at he
  exact he

/-- Clear denominators in the finite support of a polynomial, keeping just
one word for each exponent vector. The variable type need not be finite. -/
theorem independent_of_list {ι : Type*} (x : ι → ℝ)
    (h : ∀ (s : Finset (List ι)) (p : List ι → ℤ), s.Nonempty →
      (∀ t ∈ s, p t ≠ 0) → (∀ t ∈ s, ∀ u ∈ s, t.Perm u → t = u) →
      (∑ t ∈ s, (p t : ℝ) * (t.map x).prod) ≠ 0) : AlgebraicIndependent ℚ x := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  let decode : List ι → (ι →₀ ℕ) := fun t => Multiset.toFinsupp (t : Multiset ι)
  have hinv : Function.LeftInverse decode monomialWord := by
    intro v
    simp only [decode, monomialWord, Multiset.coe_toList, Finsupp.toMultiset_toFinsupp]
  let s := P.support.image monomialWord
  let D := ∏ v ∈ P.support, (P.coeff v).den
  have hD : 0 < D := prod_pos (fun _ _ => Rat.den_pos _)
  have hdvd (v) (hv : v ∈ P.support) : (P.coeff v).den ∣ D :=
    dvd_prod_of_mem (fun u => (P.coeff u).den) hv
  let p : List ι → ℤ := fun t => integralCoeff D (P.coeff (decode t))
  have hp (t) (ht : t ∈ s) : p t ≠ 0 := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    unfold p
    rw [hinv v]
    have hmul : (D : ℚ) * P.coeff v ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne') (MvPolynomial.mem_support_iff.mp hv)
    rw [← integralCoeff_eq (hdvd v hv)] at hmul
    exact fun hz => hmul (by rw [hz, Int.cast_zero])
  have hunique (t) (ht : t ∈ s) (u) (hu : u ∈ s) (hte : t.Perm u) : t = u := by
    obtain ⟨v, _, rfl⟩ := mem_image.mp ht
    obtain ⟨w, _, rfl⟩ := mem_image.mp hu
    have he : decode (monomialWord v) = decode (monomialWord w) :=
      congrArg (fun m : Multiset ι => Multiset.toFinsupp m) (Multiset.coe_eq_coe.mpr hte)
    rw [hinv v, hinv w] at he
    exact congrArg monomialWord he
  refine h s p ((MvPolynomial.support_nonempty.mpr hne).image _) hp hunique ?_
  unfold s
  rw [sum_image hinv.injective.injOn]
  rw [P.as_sum, map_sum] at hP
  have hz := congrArg (fun z : ℝ => (D : ℝ) * z) hP
  rw [mul_sum, mul_zero] at hz
  refine Eq.trans (sum_congr rfl ?_) hz
  intro v hv
  unfold p
  rw [hinv v, integralCoeff_real (hdvd v hv), monomialWord_prod, aeval_monomial, mul_assoc]

/-- Independent rational affine changes in the variables preserve algebraic
independence. This also permits a different finite prefix in each stream. -/
theorem affine_independent {ι : Type*} {x : ι → ℝ} (h : AlgebraicIndependent ℚ x)
    (a b : ι → ℚ) (hb : ∀ i, b i ≠ 0) :
    AlgebraicIndependent ℚ (fun i => (a i : ℝ) + (b i : ℝ) * x i) := by
  let σ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ :=
    aeval (fun i => C (a i) + C (b i) * X i)
  let τ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ :=
    aeval (fun i => C ((b i)⁻¹) * (X i - C (a i)))
  have hτσ : τ.comp σ = AlgHom.id ℚ (MvPolynomial ι ℚ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, σ, τ, aeval_X, map_add, map_mul, aeval_C,
      MvPolynomial.algebraMap_eq]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (hb i), C_1, one_mul, add_sub_cancel]
  have hleft : Function.LeftInverse τ σ := fun v =>
    DFunLike.congr_fun hτσ v
  have he : (aeval x).comp σ = aeval (fun i => (a i : ℝ) + (b i : ℝ) * x i) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, σ, aeval_X, map_add, map_mul, aeval_C]
    rfl
  rw [algebraicIndependent_iff_injective_aeval, ← he]
  exact (algebraicIndependent_iff_injective_aeval.mp h).comp hleft.injective

/-- A relation in an arbitrary family has finite support in the variables. -/
theorem independent_of_subfamilies {ι : Type*} (x : ι → ℝ)
    (h : ∀ s : Finset ι, AlgebraicIndependent ℚ (fun i : ↥s => x i.val)) :
    AlgebraicIndependent ℚ x := by
  apply algebraicIndependent_of_finite_type
  intro s hs
  let f : s → ↥hs.toFinset := fun i => ⟨i.val, hs.mem_toFinset.mpr i.property⟩
  exact (h hs.toFinset).comp f (fun _ _ hi => Subtype.ext (congrArg (fun j : ↥hs.toFinset => j.val) hi))

/-- Passing to algebraic coefficients preserves injectivity of evaluation.
The variables belong to the smaller polynomial ring, and each coefficient
is integral over the rationals. The larger polynomial ring is therefore
integral over the smaller one. -/
theorem independent_algebraic_extension {ι : Type*} {F K : Type*}
    [Field F] [Algebra ℚ F] [CommRing K] [IsDomain K] [Algebra ℚ K]
    [Algebra.IsAlgebraic ℚ K] [Algebra K F] [IsScalarTower ℚ K F]
    {x : ι → F} (h : AlgebraicIndependent ℚ x) : AlgebraicIndependent K x := by
  let _ : Algebra (MvPolynomial ι ℚ) (MvPolynomial ι K) :=
    (MvPolynomial.map (algebraMap ℚ K)).toAlgebra
  let _ : Algebra (MvPolynomial ι ℚ) F :=
    (MvPolynomial.aeval x : MvPolynomial ι ℚ →ₐ[ℚ] F).toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial ι K) F :=
    (MvPolynomial.aeval x : MvPolynomial ι K →ₐ[K] F).toRingHom.toAlgebra
  let _ : IsScalarTower (MvPolynomial ι ℚ) (MvPolynomial ι K) F := by
    apply IsScalarTower.of_algebraMap_eq
    intro p
    change aeval x p = aeval x (MvPolynomial.map (algebraMap ℚ K) p)
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, MvPolynomial.map_C, aeval_C, IsScalarTower.algebraMap_apply ℚ K F]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, MvPolynomial.map_X, aeval_X, aeval_X, hp]
  let _ : Algebra.IsAlgebraic (MvPolynomial ι ℚ) (MvPolynomial ι K) := by
    constructor
    intro p
    apply IsIntegral.isAlgebraic
    induction p using MvPolynomial.induction_on with
    | C a =>
      exact IsIntegral.map_of_comp_eq (MvPolynomial.C : ℚ →+* MvPolynomial ι ℚ)
        (MvPolynomial.C : K →+* MvPolynomial ι K)
        (RingHom.ext fun r => MvPolynomial.map_C (algebraMap ℚ K) r)
        (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).isIntegral
    | add p q hp hq => exact hp.add hq
    | mul_X p i hp =>
      apply hp.mul
      rw [← MvPolynomial.map_X (algebraMap ℚ K) i]
      exact isIntegral_algebraMap (x := (X i : MvPolynomial ι ℚ))
  exact Algebra.IsAlgebraic.injective_tower_top (R := MvPolynomial ι ℚ) (A := F)
    (MvPolynomial ι K) h

/-- Independence over the real algebraic numbers. -/
theorem independent_real_algebraic {ι : Type*} {x : ι → ℝ} (h : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent (Subalgebra.algebraicClosure ℚ ℝ) x :=
  independent_algebraic_extension h

/-- Independence of the complex images over all algebraic numbers in ℂ. -/
theorem independent_complex_algebraic {ι : Type*} {x : ι → ℝ} (h : AlgebraicIndependent ℚ x) :
    AlgebraicIndependent (Subalgebra.algebraicClosure ℚ ℂ) (fun i => (x i : ℂ)) := by
  have hx : AlgebraicIndependent ℚ (fun i => (x i : ℂ)) :=
    h.map' (f := IsScalarTower.toAlgHom ℚ ℝ ℂ) Complex.ofReal_injective
  exact independent_algebraic_extension hx

end PolySeam
end

#print axioms PolySeam.independent_of_list
#print axioms PolySeam.affine_independent
#print axioms PolySeam.independent_of_subfamilies
#print axioms PolySeam.independent_real_algebraic
#print axioms PolySeam.independent_complex_algebraic
