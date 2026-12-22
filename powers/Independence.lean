module
public import Setup

@[expose] public section

/-!
# Passing from integral supports to algebraic independence

The variables of an MvPolynomial have zero-based indices. Translating
the support by one sends the variable at index m to the power m+1.
The common set of powers is finite even though the family is infinite.
-/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace PowerSeam

private def raiseIndex (v : ℕ →₀ ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => v m

private theorem raiseIndex_injective : Function.Injective raiseIndex := by
  intro v w h
  apply Finsupp.ext
  intro m
  exact congrFun h (m+1)

private theorem lower_raise (v : ℕ →₀ ℕ) :
    Function.invFun raiseIndex (raiseIndex v) = v :=
  Function.leftInverse_invFun raiseIndex_injective v

private theorem shifted_product (T : Finset ℕ) (v : ℕ →₀ ℕ) (hv : v.support ⊆ T) :
    (v.prod fun i a => Seam.concat i ^ a) =
      monoVal (T.image Nat.succ) digits (raiseIndex v) := by
  have hs : Set.InjOn Nat.succ ↑T := fun _ _ _ _ h => Nat.succ.inj h
  change (∏ i ∈ v.support, Seam.concat i ^ v i) = _
  calc
    _ = ∏ i ∈ T, Seam.concat i ^ v i := by
      apply Finset.prod_subset hv
      intro i _ hi
      have hz : v i = 0 := by
        by_contra hn
        exact hi (Finsupp.mem_support_iff.mpr hn)
      rw [hz, pow_zero]
    _ = ∏ n ∈ T.image Nat.succ, digits n ^ raiseIndex v n :=
      (Finset.prod_image (f := fun n : ℕ => digits n ^ raiseIndex v n) hs).symm
    _ = _ := (Finset.prod_coe_sort (T.image Nat.succ)
      (fun n => digits n ^ raiseIndex v n)).symm

private theorem shifted_eval (P : MvPolynomial ℕ ℤ) (T : Finset ℕ)
    (hT : ∀ v ∈ P.support, v.support ⊆ T) :
    aeval Seam.concat P =
      poly (T.image Nat.succ) (P.support.image raiseIndex)
        (fun e => P.coeff (Function.invFun raiseIndex e)) digits := by
  unfold poly
  rw [Finset.sum_image raiseIndex_injective.injOn]
  conv_lhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  simp only [lower_raise]
  rw [aeval_monomial, shifted_product T v (hT v hv), algebraMap_int_eq]
  rfl

/-- Nonvanishing for finitely supported integer coefficient systems
implies algebraic independence of the full sequence over the rationals. -/
theorem independent_of_nonvanish
    (nonvanish : ∀ (S : Finset ℕ) (s : Finset (ℕ → ℕ)) (p : (ℕ → ℕ) → ℤ),
      (∀ n ∈ S, 0 < n) → Supported S s → (∃ e ∈ s, p e ≠ 0) →
      poly S s p digits ≠ 0) :
    AlgebraicIndependent ℚ Seam.concat := by
  have : Algebra.IsAlgebraic ℤ ℚ :=
    ⟨fun z => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℚ).mpr (.of_finite ℚ z)⟩
  apply AlgebraicIndependent.extendScalars (R := ℤ)
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  let T := P.support.biUnion (fun v => v.support)
  have hT : ∀ v ∈ P.support, v.support ⊆ T := by
    intro v hv i hi
    exact Finset.mem_biUnion.mpr ⟨v, hv, hi⟩
  have hpos : ∀ n ∈ T.image Nat.succ, 0 < n := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    exact Nat.succ_pos i
  have hs : Supported (T.image Nat.succ) (P.support.image raiseIndex) := by
    intro e he n hn
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    cases n with
    | zero => rfl
    | succ i =>
      change v i = 0
      by_contra hi
      exact hn (Finset.mem_image.mpr ⟨i, hT v hv (Finsupp.mem_support_iff.mpr hi), rfl⟩)
  refine nonvanish (T.image Nat.succ) (P.support.image raiseIndex)
    (fun e => P.coeff (Function.invFun raiseIndex e)) hpos hs ?_ ?_
  · obtain ⟨v, hv⟩ := MvPolynomial.support_nonempty.mpr hne
    refine ⟨raiseIndex v, Finset.mem_image_of_mem _ hv, ?_⟩
    rw [lower_raise]
    exact MvPolynomial.mem_support_iff.mp hv
  · exact (shifted_eval P T hT).symm.trans hP

end PowerSeam
end

#print axioms PowerSeam.independent_of_nonvanish
