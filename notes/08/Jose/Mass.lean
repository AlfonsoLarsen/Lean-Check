module
public import Jose.EvalDefs

@[expose] public section

/-! Weighted coefficient bounds for every finite cut of the substituted polynomial. -/

noncomputable section
open MvPolynomial Finset
namespace Jose
variable {ι σ : Type}

theorem mass_nonneg (a : ι → ℕ → ℕ) {q : ℝ} (hq : 0 ≤ q)
    (R : MvPolynomial (ι × ℕ) ℤ) : 0 ≤ mass a q R := by
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hq _)

private theorem mass_enlarge (a : ι → ℕ → ℕ) (q : ℝ)
    (R : MvPolynomial (ι × ℕ) ℤ) {s : Finset ((ι × ℕ) →₀ ℕ)} (h : R.support ⊆ s) :
    mass a q R = ∑ t ∈ s, |(R.coeff t : ℝ)| * q ^ wt a (toWord t) := by
  exact Finset.sum_subset h fun _ _ ht => by simp [MvPolynomial.notMem_support_iff.mp ht]

private theorem mass_add_le (a : ι → ℕ → ℕ) {q : ℝ} (hq : 0 ≤ q)
    (R T : MvPolynomial (ι × ℕ) ℤ) :
    mass a q (R + T) ≤ mass a q R + mass a q T := by
  classical
  rw [mass_enlarge a q _ (MvPolynomial.support_add (p := R) (q := T)),
    mass_enlarge a q R (subset_union_left (s₂ := T.support)),
    mass_enlarge a q T (subset_union_right (s₁ := R.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [AddMonoidAlgebra.coeff_add, add_apply, Int.cast_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hq _)

private theorem mass_sum_le (a : ι → ℕ → ℕ) {q : ℝ} (hq : 0 ≤ q)
    {α : Type} (s : Finset α) (f : α → MvPolynomial (ι × ℕ) ℤ) :
    mass a q (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass a q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mass_add_le a hq _ _).trans (add_le_add le_rfl ih)

private theorem mass_monomial (a : ι → ℕ → ℕ) (q : ℝ) (m : (ι × ℕ) →₀ ℕ) (c : ℤ) :
    mass a q (monomial m c) = |(c : ℝ)| * q ^ wt a (toWord m) := by
  classical
  rw [mass_enlarge a q _ support_monomial_subset, Finset.sum_singleton]
  simp [coeff_monomial]

private theorem mass_C (a : ι → ℕ → ℕ) (q : ℝ) (c : ℤ) :
    mass a q (C c) = |(c : ℝ)| := by
  rw [C_apply, mass_monomial]
  simp [toWord, wt]

theorem mass_mul_le (a : ι → ℕ → ℕ) {q : ℝ} (hq : 0 ≤ q)
    (R T : MvPolynomial (ι × ℕ) ℤ) :
    mass a q (R * T) ≤ mass a q R * mass a q T := by
  conv_lhs =>
    rw [R.as_sum, T.as_sum, Finset.sum_mul]
  unfold mass at *
  rw [Finset.sum_mul]
  apply (mass_sum_le a hq _ _).trans
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  apply (mass_sum_le a hq _ _).trans
  refine Finset.sum_le_sum fun u _ => le_of_eq ?_
  rw [monomial_mul_monomial, mass_monomial, Int.cast_mul, abs_mul]
  have he : wt a (toWord (t + u)) = wt a (toWord t) + wt a (toWord u) := by
    simp [wt, toWord, Finsupp.toMultiset_add]
  rw [he, pow_add]
  ring

private theorem mass_C_mul_X (a : ι → ℕ → ℕ) (q : ℝ) (c : ℤ) (v : ι × ℕ) :
    mass a q (C c * X v) = |(c : ℝ)| * q ^ (a v.1 v.2) := by
  rw [X, C_mul_monomial, mass_monomial]
  simp [toWord, wt, Finsupp.toMultiset_single]

private theorem mass_subPoly_bound (a : ι → ℕ → ℕ) (A : ι × ℕ → σ → ℤ) (b : σ → ℤ)
    (q : ℝ) (hq : 0 < q)
    (hs : ∀ j, Summable (fun v : ι × ℕ => |(A v j : ℝ)| * q ^ (a v.1 v.2)))
    (P : MvPolynomial σ ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ S : Finset (ι × ℕ), mass a q (subPoly A b S P) ≤ K := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨|(c : ℝ)|, abs_nonneg _, fun S => ?_⟩
    rw [subPoly, aeval_C]
    exact le_of_eq (mass_C a q c)
  | add P Q hp hq' =>
    obtain ⟨K, hk, hu⟩ := hp
    obtain ⟨L, hl, hv⟩ := hq'
    refine ⟨K + L, add_nonneg hk hl, fun S => ?_⟩
    rw [map_add]
    exact (mass_add_le a hq.le _ _).trans (add_le_add (hu S) (hv S))
  | mul_X P j hp =>
    obtain ⟨K, hk, hu⟩ := hp
    let f (v : ι × ℕ) : ℝ := |(A v j : ℝ)| * q ^ (a v.1 v.2)
    have hf : ∀ v, 0 ≤ f v := fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg hq.le _)
    refine ⟨K * (|(b j : ℝ)| + ∑' v, f v),
      mul_nonneg hk (add_nonneg (abs_nonneg _) (tsum_nonneg hf)), fun S => ?_⟩
    rw [map_mul]
    apply (mass_mul_le a hq.le _ _).trans
    refine mul_le_mul (hu S) ?_ (mass_nonneg a hq.le _) hk
    rw [subPoly, aeval_X]
    apply (mass_add_le a hq.le _ _).trans
    rw [mass_C]
    refine add_le_add le_rfl ?_
    apply (mass_sum_le a hq.le _ _).trans
    simp_rw [mass_C_mul_X]
    exact (hs j).sum_le_tsum S fun v _ => hf v

/-- For a fixed finite monomial set the weighted coefficient bound is linear in the
    height, with the same constant for all finite subsets of the exponent labels. -/
theorem mass_bound (a : ι → ℕ → ℕ) (A : ι × ℕ → σ → ℤ) (b : σ → ℤ)
    (q : ℝ) (hq : 0 < q)
    (hs : ∀ j, Summable (fun v : ι × ℕ => |(A v j : ℝ)| * q ^ (a v.1 v.2)))
    (F : Finset (σ →₀ ℕ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ℝ), 0 ≤ H → ∀ P : MvPolynomial σ ℤ, P.support ⊆ F →
      (∀ t, |(P.coeff t : ℝ)| ≤ H) → ∀ S : Finset (ι × ℕ), mass a q (subPoly A b S P) ≤ C * H := by
  choose K hK hu using fun t : σ →₀ ℕ =>
    mass_subPoly_bound a A b q hq hs (monomial t 1)
  refine ⟨1 + ∑ t ∈ F, K t, add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun t _ => hK t), ?_⟩
  intro H hH P hP hc S
  conv_lhs => rw [P.as_sum, map_sum]
  apply (mass_sum_le a hq.le _ _).trans
  have hb : ∑ t ∈ P.support, K t ≤ 1 + ∑ t ∈ F, K t :=
    (Finset.sum_le_sum_of_subset_of_nonneg hP (fun t _ _ => hK t)).trans
      (le_add_of_nonneg_left zero_le_one)
  apply le_trans _ (mul_le_mul_of_nonneg_right hb hH)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  have hm : monomial t (P.coeff t) = C (P.coeff t) * monomial t 1 := by
    rw [C_mul_monomial, mul_one]
  rw [hm, map_mul, mul_comm (K t)]
  apply (mass_mul_le a hq.le _ _).trans
  refine mul_le_mul ?_ (hu t S) (mass_nonneg a hq.le _) hH
  rw [subPoly, aeval_C]
  exact (mass_C a q (P.coeff t)).le.trans (hc t)

end Jose
