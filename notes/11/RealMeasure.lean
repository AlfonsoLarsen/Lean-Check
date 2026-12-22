module
public import Setup

@[expose] public section

/-!
# A real height bound for multivariate polynomials

For fixed total degree, all exponent vectors occur in one finite box.
Passing to that box before choosing a constant makes the bound uniform
in the support. Rounding the real height up costs a factor two in K.
-/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace PowerSeam

/-- Integer height estimate on a prescribed finite set of exponents.
The coefficients may vanish at any proper subset of this set. -/
def Measure (S : Finset ℕ) : Prop :=
  ∀ s : Finset (ℕ → ℕ), Supported S s → ∃ K : ℕ, ∀ (H : ℕ) (p : (ℕ → ℕ) → ℤ),
    (∀ r ∈ s, (p r).natAbs ≤ 10^H) → (∃ r ∈ s, p r ≠ 0) →
    1 / (10:ℝ)^(K*(H+1)) ≤ |poly S s p digits|

private def expBox (S : Finset ℕ) (d : ℕ) : Finset (↥S →₀ ℕ) :=
  (univ : Finset (↥S → Fin (d+1))).image
    (fun w => Finsupp.equivFunOnFinite.symm (fun i => (w i).val))

private theorem support_in_box (S : Finset ℕ) (d : ℕ) (P : MvPolynomial (↥S) ℤ)
    (hd : P.totalDegree ≤ d) : P.support ⊆ expBox S d := by
  intro v hv
  have hle (i : ↥S) : v i ≤ d :=
    (MvPolynomial.monomial_le_degreeOf i hv).trans
      ((MvPolynomial.degreeOf_le_totalDegree P i).trans hd)
  let w : ↥S → Fin (d+1) := fun i => ⟨v i, Nat.lt_succ_of_le (hle i)⟩
  unfold expBox
  refine Finset.mem_image.mpr ⟨w, mem_univ _, ?_⟩
  apply Finsupp.equivFunOnFinite.injective
  simp only [Equiv.apply_symm_apply]
  rfl

private def expandExp (S : Finset ℕ) (v : ↥S →₀ ℕ) (n : ℕ) : ℕ :=
  if h : n ∈ S then v ⟨n, h⟩ else 0

private def restrictExp (S : Finset ℕ) (e : ℕ → ℕ) : ↥S →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : ↥S => e i.val)

private theorem expand_at (S : Finset ℕ) (v : ↥S →₀ ℕ) (i : ↥S) :
    expandExp S v i.val = v i := by
  simp [expandExp, i.property]

private theorem restrict_expand (S : Finset ℕ) (v : ↥S →₀ ℕ) :
    restrictExp S (expandExp S v) = v := by
  apply Finsupp.equivFunOnFinite.injective
  rw [restrictExp, Equiv.apply_symm_apply]
  funext i
  exact expand_at S v i

private theorem box_supported (S : Finset ℕ) (d : ℕ) :
    Supported S ((expBox S d).image (expandExp S)) := by
  intro e he n hn
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
  simp [expandExp, hn]

private theorem eval_box (S : Finset ℕ) (d : ℕ) (P : MvPolynomial (↥S) ℤ)
    (hd : P.totalDegree ≤ d) :
    MvPolynomial.aeval (fun i : ↥S => digits i.val) P =
      poly S ((expBox S d).image (expandExp S)) (fun e => P.coeff (restrictExp S e)) digits := by
  have hinj : Function.Injective (expandExp S) :=
    Function.LeftInverse.injective (g := restrictExp S) (restrict_expand S)
  unfold poly
  rw [Finset.sum_image hinj.injOn]
  simp only [restrict_expand]
  calc
    _ = ∑ v ∈ P.support, (P.coeff v : ℝ) * monoVal S digits (expandExp S v) := by
      conv_lhs => rw [P.as_sum, map_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hmono : (∏ i : ↥S, digits i.val ^ v i) = monoVal S digits (expandExp S v) := by
        unfold monoVal
        apply Finset.prod_congr rfl
        intro i _
        rw [expand_at]
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), hmono, algebraMap_int_eq]
      rfl
    _ = _ := by
      apply Finset.sum_subset (support_in_box S d P hd)
      intro v _ hv
      have hz : P.coeff v = 0 := by
        by_contra he
        exact hv (MvPolynomial.mem_support_iff.mpr he)
      simp [hz]

private theorem int_height_ceiling (z : ℤ) (H : ℝ) (hz : |(z:ℝ)| ≤ (10:ℝ)^H) :
    z.natAbs ≤ 10^⌈H⌉₊ := by
  have hreal : (z.natAbs:ℝ) ≤ (10:ℝ)^⌈H⌉₊ := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Real.rpow_natCast]
    exact hz.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil H))
  exact_mod_cast hreal

private theorem height_loss (K : ℕ) (H : ℝ) (hH : 0 ≤ H) :
    (10:ℝ)^(-(((2*K : ℕ):ℝ)*(H+1))) ≤ 1 / (10:ℝ)^(K*(⌈H⌉₊+1)) := by
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 10)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply neg_le_neg
  push_cast
  rw [mul_comm (2:ℝ) (K:ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [Nat.ceil_lt_add_one hH]

/-- The degree-uniform inequality for polynomial evaluation and real H. -/
theorem real_measure (S : Finset ℕ) (h : Measure S) (d : ℕ) :
    ∃ K : ℕ, ∀ H : ℝ, 0 ≤ H → ∀ P : MvPolynomial (↥S) ℤ, P ≠ 0 →
      P.totalDegree ≤ d → (∀ v, |(P.coeff v : ℝ)| ≤ (10:ℝ)^H) →
      (10:ℝ)^(-((K:ℝ)*(H+1))) ≤ |MvPolynomial.aeval (fun i : ↥S => digits i.val) P| := by
  obtain ⟨K, hK⟩ := h _ (box_supported S d)
  refine ⟨2*K, ?_⟩
  intro H hH P hP hd hcoeff
  rw [eval_box S d P hd]
  refine (height_loss K H hH).trans (hK ⌈H⌉₊ (fun e => P.coeff (restrictExp S e)) ?_ ?_)
  · intro e _
    exact int_height_ceiling _ H (hcoeff (restrictExp S e))
  · obtain ⟨v, hv⟩ := MvPolynomial.support_nonempty.mpr hP
    refine ⟨expandExp S v, Finset.mem_image_of_mem _ (support_in_box S d P hd hv), ?_⟩
    rw [restrict_expand]
    exact MvPolynomial.mem_support_iff.mp hv

end PowerSeam
end

#print axioms PowerSeam.real_measure
