module
public import Jose.EvalDefs
public import Jose.Polar

@[expose] public section

noncomputable section
namespace Jose
open MvPolynomial
variable {ι σ : Type} (A : ι × ℕ → σ → ℤ) (b : σ → ℤ) (S : Finset (ι × ℕ))

private theorem degree_sub_X (j : σ) :
    (subPoly A b S (X j)).totalDegree ≤ 1 := by
  rw [subPoly, aeval_X]
  refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; omega) ?_)
  refine totalDegree_finsetSum_le ?_
  intro v _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X]

/-- Affine substitutions do not increase total degree. -/
theorem degree_sub (P : MvPolynomial σ ℤ) : (subPoly A b S P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [monomial_eq, Finsupp.prod, map_mul, map_prod]
  refine (totalDegree_mul _ _).trans ?_
  have h : (subPoly A b S (C (P.coeff m))).totalDegree = 0 := by
    rw [subPoly, aeval_C]
    exact totalDegree_C _
  rw [h, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hm))
  unfold Finsupp.sum
  apply Finset.sum_le_sum
  intro j _
  rw [map_pow]
  exact (totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ (degree_sub_X A b S j)).trans (Nat.mul_one _).le)

variable [Fintype σ]

private theorem direction_mul_X (v : ι × ℕ) (P : MvPolynomial σ ℤ) (j : σ) :
    direction A v (P * X j) = direction A v P * X j + P * C (A v j) := by
  classical
  simp only [direction, pderiv_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm
  · rw [Finset.sum_eq_single j]
    · rw [pderiv_X_self, mul_one, mul_comm]
    · intro l _ hlj
      rw [pderiv_X_of_ne (Ne.symm hlj), mul_zero, mul_zero]
    · simp

omit [Fintype σ] in
private theorem sub_X_pderiv (v : ι × ℕ) (hv : v ∈ S) (j : σ) :
    pderiv v (subPoly A b S (X j)) = subPoly A b S (C (A v j)) := by
  classical
  rw [subPoly, aeval_X, map_add, pderiv_C, zero_add, map_sum, aeval_C]
  rw [Finset.sum_eq_single_of_mem v hv]
  · rw [pderiv_C_mul, pderiv_X_self, mul_one]
    rfl
  · intro w _ hw
    rw [pderiv_C_mul, pderiv_X_of_ne hw, mul_zero]

/-- Differentiation after substituting the finite cut is exactly the
directional derivative with the corresponding atom as its direction. -/
theorem chain_sub (P : MvPolynomial σ ℤ) (v : ι × ℕ) (hv : v ∈ S) :
    subPoly A b S (direction A v P) = pderiv v (subPoly A b S P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    rw [direction_zero _ _ _ (totalDegree_C _), map_zero, subPoly, aeval_C]
    exact pderiv_C.symm
  | add P Q hp hq =>
    have ha : direction A v (P + Q) = direction A v P + direction A v Q := by
      simp only [direction, map_add, mul_add, Finset.sum_add_distrib]
    rw [ha, map_add, hp, hq, map_add, map_add]
  | mul_X P j hp =>
    rw [direction_mul_X, map_add, map_mul, map_mul, hp, map_mul, pderiv_mul,
      sub_X_pderiv _ _ _ v hv]

end Jose
