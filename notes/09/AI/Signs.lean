module

public import Star.NestedFrequent
public import Star.Product
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# A product and its signed increments

The two recurrent signs suffice for linear independence of 1, P and T over
the algebraic numbers. This file does not assume joint transcendence.
-/

@[expose] public section
open Filter Topology
namespace SeamAI
section Linear
open Polynomial
noncomputable section

def signsPrefix (α : ℂ) (u : ℕ → ℕ) (k : ℕ) : ℂ :=
  ∏ i ∈ Finset.range k, (1 + α ^ u i)

def signsP (α : ℂ) (u : ℕ → ℕ) : ℂ := ∏' k, (1 + α ^ u k)

def signsT (α : ℂ) (u : ℕ → ℕ) (σ : ℕ → ℂ) : ℂ :=
  ∑' k, σ k * α ^ u k * signsPrefix α u k

variable {α : ℂ} {u : ℕ → ℕ} {σ : ℕ → ℂ}

theorem signs_multipliable (hα : ‖α‖ < 1) (hu : StrictMono u) :
    Multipliable (fun k => 1 + α ^ u k) :=
  Star.product_multipliable hα hu

theorem signs_factor_ne_zero (hα : ‖α‖ < 1) (hp : ∀ k, 0 < u k) (k : ℕ) :
    1 + α ^ u k ≠ 0 := by
  intro h
  have he : α ^ u k = -1 := eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  have hn : ‖α ^ u k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hα (hp k).ne'
  simp [he] at hn

theorem signs_nonzero (hα : ‖α‖ < 1) (hu : StrictMono u) (hp : ∀ k, 0 < u k) :
    signsP α u ≠ 0 := by
  apply tprod_one_add_ne_zero_of_summable (f := fun k => α ^ u k) (signs_factor_ne_zero hα hp)
  simpa only [norm_pow, Function.comp_def] using
    (summable_geometric_of_lt_one (norm_nonneg _) hα).comp_injective hu.injective

theorem signs_tendsto (hα : ‖α‖ < 1) (hu : StrictMono u) :
    Tendsto (signsPrefix α u) atTop (𝓝 (signsP α u)) :=
  (signs_multipliable hα hu).hasProd.tendsto_prod_nat

theorem signs_summable (hα : ‖α‖ < 1) (hu : StrictMono u)
    (hs : ∀ k, σ k = 1 ∨ σ k = -1) :
    Summable (fun k => σ k * α ^ u k * signsPrefix α u k) := by
  obtain ⟨B,hB⟩ := (signs_tendsto hα hu).norm.bddAbove_range
  apply Summable.of_norm_bounded
    (((summable_geometric_of_lt_one (norm_nonneg _) hα).comp_injective hu.injective).mul_right B)
  intro k
  have hn : ‖σ k‖ = 1 := by rcases hs k with h|h <;> simp [h]
  rw [norm_mul, norm_mul, hn, one_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (hB (Set.mem_range_self k)) (pow_nonneg (norm_nonneg _) _)

theorem signs_increments (hα : ‖α‖ < 1) (hu : StrictMono u) :
    HasSum (fun k => α ^ u k * signsPrefix α u k) (signsP α u - 1) := by
  have hs : Summable (fun k => α ^ u k * signsPrefix α u k) := by
    simpa only [one_mul] using
      signs_summable (σ := fun _ => 1) hα hu (fun _ => Or.inl rfl)
  have he (k : ℕ) : ∑ i ∈ Finset.range k, α ^ u i * signsPrefix α u i =
      signsPrefix α u k - 1 := by
    induction k with
    | zero => simp [signsPrefix]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, show signsPrefix α u (k+1) =
        signsPrefix α u k * (1 + α ^ u k) from Finset.prod_range_succ _ _]
      ring
  have ht := hs.hasSum.tendsto_sum_nat
  simp only [he] at ht
  have hz := tendsto_nhds_unique ht ((signs_tendsto hα hu).sub_const 1)
  exact hz ▸ hs.hasSum

theorem signs_frequent {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hpos : ∃ᶠ k in atTop, σ k = 1) (hneg : ∃ᶠ k in atTop, σ k = -1) :
    ∃ᶠ k in atTop, a + b * σ k ≠ 0 := by
  by_cases h : a + b = 0
  · have hg : a - b ≠ 0 := by
      intro h'
      have he := sub_eq_zero.mp h'
      rw [he, ← two_mul] at h
      have hb : b = 0 := (mul_eq_zero.mp h).resolve_left two_ne_zero
      exact hab.elim (fun ha => ha (he.trans hb)) (fun hnb => hnb hb)
    exact hneg.mono fun k hk => by simpa only [hk, mul_neg_one, ← sub_eq_add_neg] using hg
  · exact hpos.mono fun k hk => by simpa only [hk, mul_one] using h

/-- Every nontrivial algebraic linear combination of the two limits is transcendental. -/
theorem signs_combination
    (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ)))
    (hs : ∀ k, σ k = 1 ∨ σ k = -1)
    (hpos : ∃ᶠ k in atTop, σ k = 1) (hneg : ∃ᶠ k in atTop, σ k = -1)
    {a b : ℂ} (hA : IsAlgebraic ℚ a) (hB : IsAlgebraic ℚ b) (hab : a ≠ 0 ∨ b ≠ 0) :
    Transcendental ℚ (a * signsP α u + b * signsT α u σ) := by
  have hfin : (Set.range σ).Finite := by
    apply (Set.finite_singleton (-(1:ℂ))).insert (1:ℂ) |>.subset
    rintro z ⟨i, rfl⟩
    exact hs i
  let _ : Finite (Set.range σ) := hfin
  let P := fun i : Set.range σ => C (a + b * i.val) * X
  have hX (n : ℕ) : IsAlgebraic ℚ ((X : Polynomial ℂ).coeff n) := by
    rw [coeff_X]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  have hI (i : Set.range σ) (n : ℕ) : IsAlgebraic ℚ ((1 : Polynomial ℂ).coeff n) := by
    rw [coeff_one]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  have hP (i : Set.range σ) (n : ℕ) : IsAlgebraic ℚ ((P i).coeff n) := by
    have hi : IsAlgebraic ℚ i.val := by
      obtain ⟨k,hk⟩ := i.property
      rw [← hk]
      rcases hs k with h|h
      · rw [h]; exact isAlgebraic_one
      · rw [h]; exact isAlgebraic_one.neg
    unfold P
    rw [coeff_C_mul]
    exact (hA.add (hB.mul hi)).mul (hX n)
  have hf : ∃ᶠ k in atTop, (P (Set.rangeFactorization σ k)).coeff 1 ≠ 0 := by
    refine (signs_frequent hab hpos hneg).mono fun k hk => ?_
    rw [show P (Set.rangeFactorization σ k) = C (a + b * σ k) * X from rfl,
      coeff_C_mul, coeff_X_one, mul_one]
    exact hk
  have ht := Star.nested_masks_frequent P (fun _ => 1) (fun _ => X) (fun _ => 1)
    hP hI (fun _ => hX) hI (by simp [P]) (by simp) (by simp) (by simp)
    α ha ha0 ha1 u hu hp r hr hn hl (Set.rangeFactorization σ) hf (by simp)
    (by simpa only [eval_X, eval_one, div_one] using signs_factor_ne_zero ha1 hp)
  have hz : Transcendental ℚ (∑' k, (a + b * σ k) * α ^ u k * signsPrefix α u k) := by
    have hσ (k : ℕ) : (Set.rangeFactorization σ k).val = σ k := rfl
    simpa only [P, eval_mul, eval_C, eval_X, eval_one, div_one, signsPrefix, hσ] using ht
  have hh := ((signs_increments ha1 hu).mul_left a).add
    ((signs_summable ha1 hu hs).hasSum.mul_left b)
  have he : (∑' k, (a + b * σ k) * α ^ u k * signsPrefix α u k) =
      (a * signsP α u + b * signsT α u σ) - a := by
    refine (tsum_congr (fun k => show _ = a * (α ^ u k * signsPrefix α u k) +
      b * (σ k * α ^ u k * signsPrefix α u k) by ring)).trans ?_
    rw [hh.tsum_eq]
    unfold signsT
    ring
  exact fun h => hz (he.symm ▸ (h.sub hA))

/-- Linear independence over the relative algebraic closure of ℚ in ℂ. -/
theorem signs_linearIndependent
    (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ)))
    (hs : ∀ k, σ k = 1 ∨ σ k = -1)
    (hpos : ∃ᶠ k in atTop, σ k = 1) (hneg : ∃ᶠ k in atTop, σ k = -1) :
    LinearIndependent (algebraicClosure ℚ ℂ) ![1, signsP α u, signsT α u σ] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  change (c 0 : ℂ) * 1 + (c 1 : ℂ) * signsP α u + (c 2 : ℂ) * signsT α u σ = 0 at hc
  rw [mul_one, add_assoc] at hc
  have hci (i : Fin 3) : IsAlgebraic ℚ (c i : ℂ) := mem_algebraicClosure_iff.mp (c i).property
  have he : (c 1 : ℂ) * signsP α u + (c 2 : ℂ) * signsT α u σ = -(c 0 : ℂ) :=
    eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  have hz : ¬ ((c 1 : ℂ) ≠ 0 ∨ (c 2 : ℂ) ≠ 0) := fun h =>
    signs_combination ha ha0 ha1 hu hp r hr hn hl hs hpos hneg (hci 1) (hci 2) h
      (he.symm ▸ (hci 0).neg)
  push Not at hz
  have h0 : (c 0 : ℂ) = 0 := by simpa only [hz.1, hz.2, zero_mul, add_zero] using hc
  intro i
  apply Subtype.ext
  fin_cases i
  · exact h0
  · exact hz.1
  · exact hz.2

end
end Linear

noncomputable section
open MvPolynomial

def signsUV (α : ℂ) (u : ℕ → ℕ) (σ : ℕ → ℂ) : Fin 2 → ℂ :=
  ![signsP α u + signsT α u σ, signsP α u - signsT α u σ]

/-- The full independence goal, kept separate from the linear independence already proved. -/
def SignsGoal (α : ℂ) (u : ℕ → ℕ) (σ : ℕ → ℂ) : Prop :=
  AlgebraicIndependent ℚ ![signsP α u, signsT α u σ]

variable {α : ℂ} {u : ℕ → ℕ} {σ : ℕ → ℂ}

theorem signs_goal_iff :
    SignsGoal α u σ ↔
    AlgebraicIndependent (algebraicClosure ℚ ℂ) ![signsP α u, signsT α u σ] :=
  Algebra.IsAlgebraic.algebraicIndependent_iff ℚ _

/-- In these coordinates a single step changes exactly one coordinate. -/
theorem signs_goal_of_uv (h : AlgebraicIndependent ℚ (signsUV α u σ)) :
    SignsGoal α u σ := by
  let L : Fin 2 → MvPolynomial (Fin 2) ℚ :=
    ![C (1/2 : ℚ) * (X 0 + X 1), C (1/2 : ℚ) * (X 0 - X 1)]
  let W : Fin 2 → MvPolynomial (Fin 2) ℚ := ![X 0 + X 1, X 0 - X 1]
  have hleft : (aeval W).comp (aeval L) = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    have half : C (1/2 : ℚ) * 2 = (1 : MvPolynomial (Fin 2) ℚ) := by
      rw [← map_ofNat C 2, ← map_mul]
      norm_num
    fin_cases i <;> simp [W,L] <;> ring_nf <;> rw [mul_right_comm, half, one_mul]
  have hv : (aeval (signsUV α u σ)).comp (aeval L) =
      aeval ![signsP α u, signsT α u σ] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [signsUV, L] <;> ring
  rw [SignsGoal, algebraicIndependent_iff]
  intro p hp
  rw [← hv, AlgHom.comp_apply] at hp
  have hz := h.eq_zero_of_aeval_eq_zero _ hp
  have he := DFunLike.congr_fun hleft p
  rw [AlgHom.comp_apply, hz, map_zero, AlgHom.id_apply] at he
  exact he.symm

theorem signs_degree_drop {H : MvPolynomial (Fin 2) ℚ} {i : Fin 2}
    (hne : pderiv i H ≠ 0) : (pderiv i H).totalDegree < H.totalDegree := by
  have hpos : 0 < H.totalDegree := by
    by_contra! h
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h), pderiv_C] at hne
    exact hne rfl
  apply (Finset.sup_lt_iff hpos).mpr
  intro m hm
  have hn := mem_support_iff.mp hm
  rw [coeff_pderiv] at hn
  have hm' := mem_support_iff.mpr (left_ne_zero_of_mul hn)
  have h := le_totalDegree hm'
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at h
  exact h

theorem signs_one_variable {v : Fin 2 → ℂ} (ht : ∀ j, Transcendental ℚ (v j))
    {H : MvPolynomial (Fin 2) ℚ} (he : aeval v H = 0)
    {i : Fin 2} (hd : pderiv i H = 0) : H = 0 := by
  have hi : i ∉ H.vars := by
    intro hv
    obtain ⟨m,hm,hmi⟩ := (mem_vars_iff_mem_support i).mp hv
    have h := coeff_pderiv (i := i) H (m - Finsupp.single i 1)
    rw [hd, Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hmi)] at h
    change (0:ℚ) = _ at h
    exact (mul_ne_zero (mem_support_iff.mp hm) (by positivity)) h.symm
  let j : Fin 2 := 1 - i
  have hj (a : Fin 2) (ha : a ∈ H.vars) : a = j := by
    have hne : a ≠ i := fun h => hi (h ▸ ha)
    unfold j
    fin_cases a <;> fin_cases i <;> first | rfl | exact (hne rfl).elim
  let U : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Polynomial ℚ := aeval (fun _ => Polynomial.X)
  have hsub {S : Type} [CommSemiring S] [Algebra ℚ S] (g : Fin 2 → S) :
      Polynomial.aeval (g j) (U H) = aeval g H := by
    have hc : (Polynomial.aeval (g j)).comp U = aeval (fun _ => g j) := by
      apply MvPolynomial.algHom_ext
      simp [U]
    rw [← AlgHom.comp_apply, hc, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
    exact eval₂Hom_congr' rfl (fun a ha _ => congrArg g (hj a ha).symm) rfl
  have hUH : U H = 0 := transcendental_iff.mp (ht j) _ ((hsub v).trans he)
  have h := hsub (X : Fin 2 → MvPolynomial (Fin 2) ℚ)
  rw [hUH, map_zero, aeval_X_left_apply] at h
  exact h.symm

theorem signs_minimal_relation {v : Fin 2 → ℂ} (ht : ∀ j, Transcendental ℚ (v j))
    (h : ¬ AlgebraicIndependent ℚ v) :
    ∃ H : MvPolynomial (Fin 2) ℚ, H ≠ 0 ∧ aeval v H = 0 ∧
      ∀ i : Fin 2, aeval v (pderiv i H) ≠ 0 := by
  classical
  rw [algebraicIndependent_iff] at h
  push Not at h
  have hm : ∃ n : ℕ, ∃ H : MvPolynomial (Fin 2) ℚ, H ≠ 0 ∧
      aeval v H = 0 ∧ H.totalDegree = n := by
    obtain ⟨F,hF,hF'⟩ := h
    exact ⟨_,F,hF',hF,rfl⟩
  obtain ⟨H,hH,he,hmin⟩ := Nat.find_spec hm
  refine ⟨H,hH,he,fun i hzero => ?_⟩
  have hn : pderiv i H ≠ 0 := fun h0 => hH (signs_one_variable ht he h0)
  have hlt := signs_degree_drop hn
  rw [hmin] at hlt
  exact Nat.find_min hm hlt ⟨_,hn,hzero,rfl⟩

/-- A failure of the full goal would give one polynomial detected at every step. -/
theorem signs_witness
    (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ)))
    (hs : ∀ k, σ k = 1 ∨ σ k = -1)
    (hpos : ∃ᶠ k in atTop, σ k = 1) (hneg : ∃ᶠ k in atTop, σ k = -1)
    (h : ¬ SignsGoal α u σ) :
    ∃ H : MvPolynomial (Fin 2) ℚ, H ≠ 0 ∧ aeval (signsUV α u σ) H = 0 ∧
      ∀ i : Fin 2, aeval (signsUV α u σ) (pderiv i H) ≠ 0 := by
  apply signs_minimal_relation _ (fun hi => h (signs_goal_of_uv hi))
  intro j
  have h' (b : ℂ) (hb : IsAlgebraic ℚ b) := signs_combination ha ha0 ha1 hu hp r hr hn hl hs hpos hneg
    (a := 1) isAlgebraic_one hb (Or.inl one_ne_zero)
  fin_cases j
  · change Transcendental ℚ (signsP α u + signsT α u σ)
    simpa only [one_mul] using h' 1 isAlgebraic_one
  · change Transcendental ℚ (signsP α u - signsT α u σ)
    simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg] using
      h' (-1) isAlgebraic_one.neg

end
end SeamAI
