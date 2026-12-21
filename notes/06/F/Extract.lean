module

public import F.Pick

/-! Extracting a nonzero coefficient, allowing arbitrary units on geometric supports. -/

@[expose] public section
namespace Fred
open PowerSeries
noncomputable section

variable {K ι : Type} [Field K]

private def amp (d : ι → ℕ) (f : ι → PowerSeries K) (Q : Multiset (ι × ℕ)) : K :=
  (Q.map (fun p => coeff (d p.1 ^ p.2) (f p.1))).prod

private lemma amp_ne_zero (d : ι → ℕ) (f : ι → PowerSeries K)
    (hs : ∀ i n, coeff n (f i) ≠ 0 ↔ ∃ j : ℕ, n = d i ^ j)
    (M : Multiset (ι × ℕ)) : amp d f M ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro hz
  obtain ⟨⟨i,j⟩,_,he⟩ := Multiset.mem_map.mp hz
  exact (hs i _).mpr ⟨j,rfl⟩ he

/-- The count is a natural number. Permuting repeated factors cannot introduce
cancellation, even when the coefficients have different signs or phases. -/
private lemma coeff_count (d : ι → ℕ) (f : ι → PowerSeries K)
    (hs : ∀ i n, coeff n (f i) ≠ 0 ↔ ∃ j : ℕ, n = d i ^ j)
    (I : Multiset ι) (N : ℕ) (w v : K)
    (hu : ∀ Q : Multiset (ι × ℕ), Q.map Prod.fst = I → cost d Q = N → w * amp d f Q = v) :
    ∃ a : ℕ, w * coeff N (I.map f).prod = (a : K) * v ∧
      ((∃ Q : Multiset (ι × ℕ), Q.map Prod.fst = I ∧ cost d Q = N) ↔ 0 < a) := by
  classical
  induction I using Multiset.induction_on generalizing N w with
  | empty =>
    by_cases hn : N = 0
    · subst N
      refine ⟨1,?_,?_⟩
      · simpa [amp] using hu 0 rfl (by simp [cost])
      · exact iff_of_true ⟨0,rfl,by simp [cost]⟩ (by decide)
    · refine ⟨0,by simp [coeff_one,hn],?_⟩
      simp [cost,Ne.symm hn]
  | @cons i I ih =>
    let A := Finset.HasAntidiagonal.antidiagonal N
    let R := fun p : ℕ × ℕ =>
      (∃ j : ℕ, p.1 = d i ^ j) ∧
      (∃ Q : Multiset (ι × ℕ), Q.map Prod.fst = I ∧ cost d Q = p.2)
    have one (p : ℕ × ℕ) (hp : p ∈ A) :
        ∃ a : ℕ, w * (coeff p.1 (f i) * coeff p.2 (I.map f).prod) = (a : K) * v ∧
          (R p ↔ 0 < a) := by
      have heq : p.1 + p.2 = N := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hj : ∃ j : ℕ, p.1 = d i ^ j
      · obtain ⟨j,hj'⟩ := hj
        have hl (Q : Multiset (ι × ℕ)) (hq : Q.map Prod.fst = I) (hn : cost d Q = p.2) :
            (w * coeff p.1 (f i)) * amp d f Q = v := by
          have hc : cost d ((i,j) ::ₘ Q) = N := by
            rw [← heq,hj',← hn]
            simp [cost]
          have ht := hu ((i,j) ::ₘ Q) (by simp [hq]) hc
          simpa [amp, mul_assoc, hj'] using ht
        obtain ⟨a,ha,hb⟩ := ih p.2 (w * coeff p.1 (f i)) hl
        exact ⟨a,by rw [← mul_assoc]; exact ha, by rw [← hb]; exact and_iff_right ⟨j,hj'⟩⟩
      · have hz : coeff p.1 (f i) = 0 := not_ne_iff.mp (mt (hs i p.1).mp hj)
        exact ⟨0,by simp [hz], by simp [R,hj]⟩
    choose! a ha hb using one
    refine ⟨∑ p ∈ A, a p,?_,?_⟩
    · rw [Multiset.map_cons, Multiset.prod_cons, coeff_mul, Finset.mul_sum, Nat.cast_sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl ha
    · constructor
      · rintro ⟨Q,hq,hn⟩
        obtain ⟨⟨b,j⟩,hmem,hb',hmap⟩ := (Multiset.map_eq_cons _ _ _ _).mpr hq
        change b = i at hb'
        subst b
        let T := Q.erase (i,j)
        let p := (d i ^ j, cost d T)
        have hp : p ∈ A := by
          apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
          have h := congrArg (cost d) (Multiset.cons_erase hmem)
          exact (show p.1 + p.2 = cost d Q by simpa [p,cost,T] using h).trans hn
        exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
          ⟨p,hp,(hb p hp).mp ⟨⟨j,rfl⟩,⟨T,hmap,rfl⟩⟩⟩
      · intro ht
        obtain ⟨p,hp,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht.ne'
        obtain ⟨⟨j,hj⟩,⟨Q,hq,hn⟩⟩ := (hb p hp).mpr (Nat.pos_of_ne_zero hne)
        refine ⟨(i,j) ::ₘ Q,by simp [hq],?_⟩
        have heq : p.1 + p.2 = N := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [← heq,hj,← hn]
        simp [cost]

private theorem prod_repr (f : ι → PowerSeries K) (m : ι →₀ ℕ) :
    ∏ i ∈ m.support, f i ^ m i = (m.toMultiset.map f).prod := by
  classical
  change m.prod (fun i k => f i ^ k) = _
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add, ha, hb]
  | single a b =>
    rw [Finsupp.prod_single_index (by simp), Finsupp.toMultiset_single]
    rw [← Multiset.coe_mapAddMonoidHom, map_nsmul, Multiset.prod_nsmul]; simp

private lemma has_rep (d : ι → ℕ) (f : ι → PowerSeries K)
    (hs : ∀ i n, coeff n (f i) ≠ 0 ↔ ∃ j : ℕ, n = d i ^ j)
    {I : Multiset ι} {N : ℕ} (hn : coeff N (I.map f).prod ≠ 0) :
    ∃ Q : Multiset (ι × ℕ), Q.map Prod.fst = I ∧ cost d Q = N := by
  by_contra h
  obtain ⟨a,ha,_⟩ := coeff_count d f hs I N 1 0 (fun Q hq he => (h ⟨Q,hq,he⟩).elim)
  exact hn (by simpa using ha)

variable [CharZero K]

private lemma unique_nonzero (d : ι → ℕ) (f : ι → PowerSeries K)
    (hs : ∀ i n, coeff n (f i) ≠ 0 ↔ ∃ j : ℕ, n = d i ^ j)
    {I : Multiset ι} (M : Multiset (ι × ℕ)) (hm : M.map Prod.fst = I)
    (hu : ∀ Q : Multiset (ι × ℕ), Q.map Prod.fst = I → cost d Q = cost d M → Q = M) :
    coeff (cost d M) (I.map f).prod ≠ 0 := by
  obtain ⟨a,ha,hu'⟩ := coeff_count d f hs I (cost d M) 1 (amp d f M)
    (fun Q hq he => by rw [hu Q hq he, one_mul])
  have ha' := (hu'.mp ⟨M,hm,rfl⟩).ne'
  rw [one_mul] at ha
  exact ha ▸ mul_ne_zero (Nat.cast_ne_zero.mpr ha') (amp_ne_zero d f hs M)

/-- If each finite monomial can be isolated as in Pick, every nonzero
polynomial over the polynomial ring in the series variable survives. -/
theorem extract (d : ι → ℕ) (hp : Pick d) (f : ι → PowerSeries K)
    (hs : ∀ i n, coeff n (f i) ≠ 0 ↔ ∃ j : ℕ, n = d i ^ j)
    (G : MvPolynomial ι (Polynomial K)) (hG : G ≠ 0) :
    MvPolynomial.aeval f G ≠ 0 := by
  classical
  let I := fun m : ι →₀ ℕ => m.toMultiset
  let T := G.support
  let E := T.sup (fun m => (G.coeff m).natDegree)
  have hE (m) (hm : m ∈ T) : (G.coeff m).natDegree ≤ E := Finset.le_sup (f := fun m => (G.coeff m).natDegree) hm
  obtain ⟨b,hb,hmax⟩ := T.exists_max_image (fun m => (I m).card)
    (MvPolynomial.support_nonempty.mpr hG)
  let T' := T.filter fun m => (I m).card = (I b).card
  obtain ⟨a,ha,hmin⟩ := T'.exists_min_image (fun m => weight d (I m))
    ⟨b,Finset.mem_filter.mpr ⟨hb,rfl⟩⟩
  obtain ⟨haT,hcard⟩ := Finset.mem_filter.mp ha
  let t := (G.coeff a).natDegree
  obtain ⟨M,hm,hu⟩ := hp (I a) E t (hE a haT)
  let N := t + cost d M
  have unique (m) (hmt : m ∈ T) (e j : ℕ) (hej : e + j = N)
      (hne : (G.coeff m).coeff e * coeff j ((I m).map f).prod ≠ 0) :
      m = a ∧ e = t ∧ j = cost d M := by
    have he : e ≤ E := by
      by_contra! hi
      exact left_ne_zero_of_mul hne (Polynomial.coeff_eq_zero_of_natDegree_lt ((hE m hmt).trans_lt hi))
    obtain ⟨Q,hq,hj⟩ := has_rep d f hs (right_ne_zero_of_mul hne)
    have hc : Q.card = (I m).card := by rw [← hq,Multiset.card_map]
    have hcond : Q.card < (I a).card ∨
        (Q.card = (I a).card ∧ weight d (I a) ≤ weight d (Q.map Prod.fst)) := by
      rw [hc,hcard,hq]
      rcases (hmax m hmt).lt_or_eq with h|h
      · exact Or.inl h
      · exact Or.inr ⟨h,hmin m (Finset.mem_filter.mpr ⟨hmt,h⟩)⟩
    obtain ⟨het,hqm⟩ := hu Q e he hcond (hj ▸ hej)
    have hi : I m = I a := hq.symm.trans ((congrArg (Multiset.map Prod.fst) hqm).trans hm)
    refine ⟨?_,het,by rw [← hj,hqm]⟩
    ext i
    simpa [I] using congrArg (Multiset.count i) hi
  intro hz
  have hc := congrArg (coeff N) hz
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum, map_zero] at hc
  simp_rw [prod_repr, show ∀ q : Polynomial K,
      algebraMap (Polynomial K) (PowerSeries K) q = (q : PowerSeries K) from fun q => rfl,
    coeff_mul, Polynomial.coeff_coe] at hc
  rw [Finset.sum_eq_single_of_mem a haT] at hc
  · rw [Finset.sum_eq_single_of_mem (t,cost d M)
        (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)] at hc
    · have hct : (G.coeff a).coeff t ≠ 0 :=
        Polynomial.coeff_natDegree.trans_ne (Polynomial.leadingCoeff_ne_zero.mpr
          (MvPolynomial.mem_support_iff.mp haT))
      have hcm := unique_nonzero d f hs M hm (fun Q hq he =>
        (hu Q t (hE a haT) (Or.inr ⟨by rw [← hq,Multiset.card_map],by rw [hq]⟩)
          (by rw [he])).2)
      exact mul_ne_zero hct hcm hc
    · intro p hp' hne
      by_contra h
      obtain ⟨_,h₁,h₂⟩ := unique a haT _ _ (Finset.HasAntidiagonal.mem_antidiagonal.mp hp') h
      exact hne (Prod.ext h₁ h₂)
  · intro m hmt hne
    apply Finset.sum_eq_zero
    intro p hp'
    by_contra h
    exact hne (unique m hmt _ _ (Finset.HasAntidiagonal.mem_antidiagonal.mp hp') h).1

#print axioms extract
end
end Fred
