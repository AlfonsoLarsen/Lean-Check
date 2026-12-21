module
public import Mathlib

@[expose] public section

noncomputable section
namespace Jose
open MvPolynomial
variable {ι σ : Type} [Fintype σ]

/-- The formal derivative in the integer direction of one selected atom. -/
def direction (A : ι × ℕ → σ → ℤ) (v : ι × ℕ) (P : MvPolynomial σ ℤ) :
    MvPolynomial σ ℤ :=
  ∑ j, C (A v j) * pderiv j P

theorem direction_zero (A : ι × ℕ → σ → ℤ) (v : ι × ℕ) (P : MvPolynomial σ ℤ)
    (h : P.totalDegree = 0) : direction A v P = 0 := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h]
  simp [direction]

theorem coeff_direction (A : ι × ℕ → σ → ℤ) (v : ι × ℕ) (P : MvPolynomial σ ℤ)
    (m : σ →₀ ℕ) :
    (direction A v P).coeff m = ∑ j, A v j * (pderiv j P).coeff m := by
  simp only [direction, coeff_sum, coeff_C_mul]

omit [Fintype σ] in
private theorem mass_inc (m : σ →₀ ℕ) (j : σ) :
    (m + Finsupp.single j 1).sum (fun _ n ↦ n) = m.sum (fun _ n ↦ n) + 1 := by
  rw [Finsupp.sum_add_index' (by intros; rfl) (by intros; rfl)]
  rw [Finsupp.sum_single_index (by rfl)]

theorem direction_degree_le (A : ι × ℕ → σ → ℤ) (v : ι × ℕ) (P : MvPolynomial σ ℤ)
    (h : 0 < P.totalDegree) : (direction A v P).totalDegree + 1 ≤ P.totalDegree := by
  apply Nat.succ_le_of_lt
  rw [totalDegree]
  refine (Finset.sup_lt_iff (show ⊥ < P.totalDegree from h)).mpr ?_
  intro m hm
  have hm' := mem_support_iff.mp hm
  rw [coeff_direction] at hm'
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm'
  rw [coeff_pderiv] at hj
  have hp : m + Finsupp.single j 1 ∈ P.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul (right_ne_zero_of_mul hj))
  have hd := le_totalDegree hp
  rw [mass_inc] at hd
  exact hd

omit [Fintype σ] in
private theorem top_pderiv (P : MvPolynomial σ ℤ) (h : 0 < P.totalDegree) :
    ∃ (m : σ →₀ ℕ) (j : σ), m.sum (fun _ n ↦ n) + 1 = P.totalDegree ∧
      (pderiv j P).coeff m ≠ 0 := by
  classical
  have hP : P ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨l,hl,he⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hP)
    (fun m ↦ m.sum (fun _ n ↦ n))
  change P.totalDegree = l.sum (fun _ n ↦ n) at he
  have hl' : l ≠ 0 := by
    rintro rfl
    simp at he
    omega
  obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr hl'
  have hsj : Finsupp.single j 1 ≤ l :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))
  let m := l - Finsupp.single j 1
  have hm : m + Finsupp.single j 1 = l := tsub_add_cancel_of_le hsj
  refine ⟨m,j,?_,?_⟩
  · rw [← mass_inc m j, hm, ← he]
  · rw [coeff_pderiv, hm]
    exact mul_ne_zero (mem_support_iff.mp hl) (by positivity)

variable [DecidableEq ι]

/-- Distinct degrees within each group prevent cancellation in the scalar polynomial. -/
private theorem linear_comb_ne_zero
    (g : σ → ι) (W : σ → Polynomial ℚ)
    (hw : ∀ j, W j ≠ 0)
    (hd : ∀ j l, g j = g l → (W j).natDegree = (W l).natDegree → j = l)
    (d : σ → ℚ) (j : σ) (hj : d j ≠ 0) :
    (∑ l ∈ Finset.univ.filter (fun l => g l = g j), Polynomial.C (d l) * W l) ≠ 0 := by
  let t := Finset.univ.filter (fun l => g l = g j ∧ d l ≠ 0)
  have hj' : j ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hj⟩
  obtain ⟨l, hl, hm⟩ := Finset.exists_max_image t (fun k => (W k).natDegree) ⟨j,hj'⟩
  obtain ⟨-, hgl, hdl⟩ := Finset.mem_filter.mp hl
  intro hf
  have he := congrArg (fun p : Polynomial ℚ => p.coeff (W l).natDegree) hf
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at he
  rw [Finset.sum_eq_single l] at he
  · rw [Polynomial.coeff_natDegree] at he
    exact mul_ne_zero hdl (Polynomial.leadingCoeff_ne_zero.mpr (hw l)) he
  · intro k hk hkl
    by_cases hk0 : d k = 0
    · rw [hk0, zero_mul]
    have hgk := (Finset.mem_filter.mp hk).2
    have hkt : k ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgk, hk0⟩
    have hlt : (W k).natDegree < (W l).natDegree :=
      lt_of_le_of_ne (hm k hkt) (fun h => hkl (hd k l (hgk.trans hgl.symm) h))
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  · exact fun h => (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgl⟩)).elim


/-- A direction lowering the total degree by exactly one can be found in any
sufficiently large block of indices in a suitable group. The size of the
block depends only on the weights and is chosen before the polynomial. -/
theorem direction_step
    (a : ι → ℕ → ℕ) (A : ι × ℕ → σ → ℤ) (ha : ∀ i, StrictMono (a i))
    (g : σ → ι) (W : σ → Polynomial ℚ) (c : σ → ℚ)
    (hc : ∀ j, c j ≠ 0) (hw : ∀ j, W j ≠ 0)
    (hd : ∀ j l, g j = g l → (W j).natDegree = (W l).natDegree → j = l)
    (hA : ∀ v j, (A v j : ℚ) = if v.1 = g j then c j * (W j).eval (a v.1 v.2 : ℚ) else 0) :
    ∃ M : ℕ, ∀ P : MvPolynomial σ ℤ, 0 < P.totalDegree →
      ∃ i : ι, ∀ s : Finset ℕ, M ≤ s.card → ∃ k ∈ s,
        (direction A (i,k) P).totalDegree + 1 = P.totalDegree ∧
        direction A (i,k) P ≠ 0 := by
  classical
  let mmax := Finset.univ.sup (fun j => (W j).natDegree)
  refine ⟨mmax + 1, ?_⟩
  intro P h
  obtain ⟨m, j, hj, hp⟩ := top_pderiv P h
  let d := fun l => c l * ((pderiv l P).coeff m : ℚ)
  have hdj : d j ≠ 0 := mul_ne_zero (hc j) (by exact_mod_cast hp)
  let F := ∑ l ∈ Finset.univ.filter (fun l => g l = g j), Polynomial.C (d l) * W l
  have hF : F ≠ 0 := linear_comb_ne_zero g W hw hd d j hdj
  have hf : F.natDegree ≤ mmax := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro l _
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (Finset.le_sup (f := fun k => (W k).natDegree) (Finset.mem_univ l))
  refine ⟨g j, ?_⟩
  intro s hs
  have hex : ∃ k ∈ s, F.eval (a (g j) k : ℚ) ≠ 0 := by
    by_contra! hzero
    apply hF
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero F
      (f := fun k : s => (a (g j) k.val : ℚ)) ?_ ?_ ?_
    · intro k l hkl
      dsimp only at hkl
      exact Subtype.ext ((ha (g j)).injective (by exact_mod_cast hkl))
    · intro k
      exact hzero k.val k.property
    · rw [Fintype.card_coe]
      omega
  obtain ⟨k, hk, hk'⟩ := hex
  have hval : ((direction A (g j,k) P).coeff m : ℚ) = F.eval (a (g j) k : ℚ) := by
    rw [coeff_direction, Int.cast_sum]
    unfold F
    rw [Polynomial.eval_finsetSum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro l _
    rw [Int.cast_mul, hA, Polynomial.eval_mul, Polynomial.eval_C]
    by_cases hgl : g l = g j
    · simp only [hgl, ↓reduceIte, d]
      ring
    · simp [hgl, Ne.symm hgl]
  have hmem : m ∈ (direction A (g j,k) P).support := by
    rw [mem_support_iff]
    intro h0
    exact hk' (hval.symm.trans (by rw [h0, Int.cast_zero]))
  refine ⟨k, hk, le_antisymm (direction_degree_le A _ P h) ?_, support_nonempty.mp ⟨m, hmem⟩⟩
  rw [← hj]
  exact Nat.add_le_add_right (le_totalDegree hmem) _

end Jose
