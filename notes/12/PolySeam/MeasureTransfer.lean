module

public import PolySeam.Transfer

@[expose] public section

/-! # Uniform height estimates after a rational affine change

The degree bound puts the source monomials in a finite box. Applying a fixed
affine substitution to that box gives a finite rational matrix, independent
of the test polynomial. A common denominator and a bound on its column sums
can therefore be paid for by fixed powers of the height.
-/

noncomputable section
namespace PolySeam
open Finset MvPolynomial

variable {ι : Type}

private def wordMeasure (x : ι → ℝ) : Prop :=
  ∀ s : Finset (List ι), s.Nonempty →
    (∀ t ∈ s, ∀ u ∈ s, t.Perm u → t = u) →
    ∃ K : ℕ, ∀ (p : List ι → ℤ) (H : ℝ), 2 ≤ H →
      (∀ t ∈ s, p t ≠ 0) → (∀ t ∈ s, |(p t : ℝ)| ≤ H) →
      1 < |∑ t ∈ s, (p t : ℝ) * (t.map x).prod| * H ^ K

private theorem ai_of_word_measure (x : ι → ℝ) (h : wordMeasure x) :
    AlgebraicIndependent ℚ x := by
  apply independent_of_list
  intro s p hs hp hu
  obtain ⟨k, hk⟩ := h s hs hu
  let H := 2 + ∑ t ∈ s, |(p t : ℝ)|
  have hH : 2 ≤ H := le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
  have hmax (t) (ht : t ∈ s) : |(p t : ℝ)| ≤ H :=
    (single_le_sum (f := fun u => |(p u : ℝ)|) (fun _ _ => abs_nonneg _) ht).trans
      (le_add_of_nonneg_left zero_le_two)
  intro hz
  have hx := hk p H hH hp hmax
  rw [hz, abs_zero, zero_mul] at hx
  exact (not_lt_of_ge zero_le_one) hx

private def valMonomial (x : ι → ℝ) (m : ι →₀ ℕ) : ℝ :=
  m.prod (fun i n => x i ^ n)

/-- Only the support can change inside a fixed finite box. Take the maximum
over its subsets and apply the measure on the nonzero part of the coefficients. -/
private theorem box_measure (x : ι → ℝ) (h : wordMeasure x) (V : Finset (ι →₀ ℕ)) :
    ∃ K : ℕ, ∀ (q : (ι →₀ ℕ) → ℤ) (H : ℝ), 2 ≤ H →
      (∀ v ∈ V, |(q v : ℝ)| ≤ H) →
      (∑ v ∈ V, (q v : ℝ) * valMonomial x v) ≠ 0 →
      1 < |∑ v ∈ V, (q v : ℝ) * valMonomial x v| * H ^ K := by
  classical
  let word (v : ι →₀ ℕ) := v.toMultiset.toList
  let exp (t : List ι) := Multiset.toFinsupp (t : Multiset ι)
  have hinv : Function.LeftInverse exp word := by
    intro v
    simp only [exp, word, Multiset.coe_toList, Finsupp.toMultiset_toFinsupp]
  have hprod (v : ι →₀ ℕ) : ((word v).map x).prod = valMonomial x v := by
    unfold word; rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
      Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index pow_zero pow_add]
    rfl
  unfold wordMeasure at h
  choose! K hK using h
  refine ⟨(V.image word).powerset.sup K, ?_⟩
  intro q H hH hq hne
  let U := V.filter (fun v => q v ≠ 0)
  let s := U.image word
  let p := fun t => q (exp t)
  have hU : U ⊆ V := filter_subset _ _
  have he : (∑ t ∈ s, (p t : ℝ) * (t.map x).prod) =
      ∑ v ∈ V, (q v : ℝ) * valMonomial x v := by
    unfold s
    rw [sum_image hinv.injective.injOn]
    calc
      _ = ∑ v ∈ U, (q v : ℝ) * valMonomial x v := by
        refine sum_congr rfl ?_
        intro v _
        unfold p; rw [hinv v, hprod]
      _ = _ := by
        refine sum_subset hU ?_
        intro v hv hnv
        have hz : q v = 0 := by
          by_contra hh
          exact hnv (mem_filter.mpr ⟨hv, hh⟩)
        rw [hz, Int.cast_zero, zero_mul]
  have hs : s.Nonempty := by
    by_contra hno
    rw [not_nonempty_iff_eq_empty.mp hno, sum_empty] at he
    exact hne he.symm
  have hu (t) (ht : t ∈ s) (u) (hu : u ∈ s) (ht' : t.Perm u) : t = u := by
    obtain ⟨v, _, rfl⟩ := mem_image.mp ht
    obtain ⟨w, _, rfl⟩ := mem_image.mp hu
    have hv : exp (word v) = exp (word w) :=
      congrArg (fun a : Multiset ι => Multiset.toFinsupp a) (Multiset.coe_eq_coe.mpr ht')
    rw [hinv v, hinv w] at hv
    exact congrArg word hv
  have hp (t) (ht : t ∈ s) : p t ≠ 0 := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    unfold p; rw [hinv v]
    exact (mem_filter.mp hv).2
  have hp' (t) (ht : t ∈ s) : |(p t : ℝ)| ≤ H := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    unfold p; rw [hinv v]
    exact hq v (hU hv)
  have hs' : s ∈ (V.image word).powerset := mem_powerset.mpr (image_mono word hU)
  rw [← he]
  exact (hK s hs hu p H hH hp hp').trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_two.trans hH)
      (le_sup (f := K) hs')) (abs_nonneg _))

private theorem degree_box [Fintype ι] (D : ℕ) :
    ∃ U : Finset (ι →₀ ℕ), ∀ P : MvPolynomial ι ℤ, P.totalDegree ≤ D → P.support ⊆ U := by
  classical
  let f (v : ι → Fin (D + 1)) : ι →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (v i).val)
  refine ⟨univ.image f, ?_⟩
  intro P hP m hm
  have hv (i : ι) : m i ≤ D :=
    (le_degreeOf_of_mem_support i hm).trans ((P.degreeOf_le_totalDegree i).trans hP)
  let v : ι → Fin (D + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hv i)⟩
  exact mem_image.mpr ⟨v, mem_univ _, Finsupp.equivFunOnFinite.symm_apply_apply m⟩

private theorem eval_as_sum {R : Type} [CommSemiring R] [Algebra R ℝ]
    (P : MvPolynomial ι R) (x : ι → ℝ) (U : Finset (ι →₀ ℕ)) (hU : P.support ⊆ U) :
    aeval x P = ∑ m ∈ U, algebraMap R ℝ (P.coeff m) * valMonomial x m := by
  calc
    _ = ∑ m ∈ P.support, algebraMap R ℝ (P.coeff m) * valMonomial x m := by
      conv_lhs => rw [P.as_sum, map_sum]
      refine sum_congr rfl ?_
      intro m _
      exact aeval_monomial _ _ _
    _ = _ := by
      apply sum_subset hU
      intro m _ hm
      rw [not_not.mp (fun h => hm (MvPolynomial.mem_support_iff.mpr h)), map_zero, zero_mul]

/-- The matrix of the affine change, with a common denominator for every row. -/
private theorem affine_matrix (x : ι → ℝ) (a c : ι → ℚ) (U : Finset (ι →₀ ℕ)) :
    ∃ (V : Finset (ι →₀ ℕ)) (R : ℕ) (z : (ι →₀ ℕ) → (ι →₀ ℕ) → ℤ),
      0 < R ∧ ∀ m ∈ U,
        (R : ℝ) * valMonomial (fun i => (a i : ℝ) + (c i : ℝ) * x i) m =
          ∑ v ∈ V, (z m v : ℝ) * valMonomial x v := by
  classical
  let f : ι → MvPolynomial ι ℚ := fun i => C (a i) + C (c i) * X i
  let T (m : ι →₀ ℕ) : MvPolynomial ι ℚ := aeval f (monomial m (1 : ℚ))
  let V := U.biUnion (fun m => (T m).support)
  let q := fun m v => (T m).coeff v
  let r := fun m => ∏ v ∈ V, (q m v).den
  let R := ∏ m ∈ U, r m
  let z := fun m v => ((R / (q m v).den : ℕ) : ℤ) * (q m v).num
  have hR : 0 < R := prod_pos fun _ _ => prod_pos fun _ _ => Rat.den_pos _
  refine ⟨V, R, z, hR, ?_⟩
  intro m hm
  have hsub : (T m).support ⊆ V := fun _ hv => mem_biUnion.mpr ⟨m, hm, hv⟩
  have he : aeval x (T m) = valMonomial (fun i => (a i : ℝ) + (c i : ℝ) * x i) m := by
    unfold T
    rw [comp_aeval_apply]
    simp only [aeval_monomial, map_one, one_mul, f, map_add, map_mul,
      aeval_C, aeval_X]
    rfl
  rw [← he, eval_as_sum (T m) x V hsub, mul_sum]
  refine sum_congr rfl ?_
  intro v hv
  have hd : (q m v).den ∣ R :=
    (dvd_prod_of_mem (fun u => (q m u).den) hv).trans (dvd_prod_of_mem r hm)
  have hz : (z m v : ℚ) = (R : ℚ) * q m v := by
    unfold z
    rw [Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num, ← mul_assoc,
      ← Nat.cast_mul, Nat.div_mul_cancel hd]
  have hr := congrArg (algebraMap ℚ ℝ) hz
  rw [map_mul, map_intCast, map_natCast] at hr
  rw [hr, mul_assoc]

private theorem affine_eval (x y : ι → ℝ) (U V : Finset (ι →₀ ℕ)) (R : ℕ)
    (z : (ι →₀ ℕ) → (ι →₀ ℕ) → ℤ)
    (hz : ∀ m ∈ U, (R : ℝ) * valMonomial y m = ∑ v ∈ V, (z m v : ℝ) * valMonomial x v)
    (P : MvPolynomial ι ℤ) (hP : P.support ⊆ U) :
    (R : ℝ) * aeval y P =
      ∑ v ∈ V, ((∑ m ∈ U, P.coeff m * z m v : ℤ) : ℝ) * valMonomial x v := by
  rw [eval_as_sum P y U hP, mul_sum]
  simp only [Int.cast_sum, Int.cast_mul, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro m hm
  change (R : ℝ) * ((P.coeff m : ℝ) * _) = _
  rw [mul_left_comm, hz m hm, mul_sum]
  refine sum_congr rfl ?_
  intro v _
  exact (mul_assoc _ _ _).symm

private theorem matrix_height (U V : Finset (ι →₀ ℕ))
    (z : (ι →₀ ℕ) → (ι →₀ ℕ) → ℤ) (R : ℕ) :
    ∃ L : ℕ, ∀ H : ℝ, 2 ≤ H → (R : ℝ) ≤ H ^ L ∧
      ∀ P : MvPolynomial ι ℤ, (∀ m, |(P.coeff m : ℝ)| ≤ H) →
        ∀ v ∈ V, |((∑ m ∈ U, P.coeff m * z m v : ℤ) : ℝ)| ≤ H ^ (L + 1) := by
  let w (v) := ∑ m ∈ U, |(z m v : ℝ)|
  have hw (v) : 0 ≤ w v := sum_nonneg (fun _ _ => abs_nonneg _)
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨L, hL⟩ := (ht.eventually (Filter.eventually_ge_atTop
    (max (R : ℝ) (∑ v ∈ V, w v)))).exists
  refine ⟨L, ?_⟩
  intro H hH
  have hh : max (R : ℝ) (∑ v ∈ V, w v) ≤ H ^ L :=
    hL.trans (pow_le_pow_left₀ zero_le_two hH _)
  refine ⟨(le_max_left _ _).trans hh, ?_⟩
  intro P hp v hv
  have hb : w v ≤ H ^ L :=
    (single_le_sum (f := w) (fun u _ => hw u) hv).trans ((le_max_right _ _).trans hh)
  rw [Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [pow_succ]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (zero_le_two.trans hH))
  unfold w
  rw [sum_mul]
  refine sum_le_sum ?_
  intro m _
  rw [Int.cast_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hp m) (abs_nonneg _)

/-- A fixed-support measure for integer linear combinations of word products
gives a uniform measure for every bounded total degree, after arbitrary
invertible rational affine changes of the individual variables. -/
theorem measure_transfer [Fintype ι] (x : ι → ℝ)
    (h : ∀ s : Finset (List ι), s.Nonempty →
      (∀ t ∈ s, ∀ u ∈ s, t.Perm u → t = u) →
      ∃ K : ℕ, ∀ (p : List ι → ℤ) (H : ℝ), 2 ≤ H →
        (∀ t ∈ s, p t ≠ 0) → (∀ t ∈ s, |(p t : ℝ)| ≤ H) →
        1 < |∑ t ∈ s, (p t : ℝ) * (t.map x).prod| * H ^ K)
    (a c : ι → ℚ) (hc : ∀ i, c i ≠ 0) (D : ℕ) :
    ∃ K : ℕ, ∀ (P : MvPolynomial ι ℤ) (H : ℝ), P ≠ 0 → P.totalDegree ≤ D → 2 ≤ H →
      (∀ m, |(P.coeff m : ℝ)| ≤ H) →
      1 < |MvPolynomial.aeval (fun i => (a i : ℝ) + (c i : ℝ) * x i) P| * H ^ K := by
  classical
  let y := fun i => (a i : ℝ) + (c i : ℝ) * x i
  have hy : AlgebraicIndependent ℤ y :=
    (affine_independent (ai_of_word_measure x h) a c hc).restrictScalars
      (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)
  obtain ⟨U, hU⟩ := degree_box (ι := ι) D
  obtain ⟨V, R, z, hR, hz⟩ := affine_matrix x a c U
  obtain ⟨L, hL⟩ := matrix_height U V z R
  obtain ⟨k, hk⟩ := box_measure x h V
  refine ⟨L + (L + 1) * k, ?_⟩
  intro P H hp hd hH hcoeff
  have hn : aeval y P ≠ 0 := fun hzero => hp (algebraicIndependent_iff.mp hy P hzero)
  obtain ⟨hR', hw⟩ := hL H hH
  let q := fun v => ∑ m ∈ U, P.coeff m * z m v
  have he : (R : ℝ) * aeval y P = ∑ v ∈ V, (q v : ℝ) * valMonomial x v :=
    affine_eval x y U V R z hz P (hU P hd)
  have hn' : (∑ v ∈ V, (q v : ℝ) * valMonomial x v) ≠ 0 :=
    he ▸ (mul_ne_zero (Nat.cast_ne_zero.mpr hR.ne') hn)
  have hb : 2 ≤ H ^ (L + 1) := hH.trans (le_self_pow₀ (one_le_two.trans hH) (Nat.succ_ne_zero L))
  have hr := hk q _ hb (hw P hcoeff) hn'
  rw [← he, abs_mul, abs_of_nonneg (Nat.cast_nonneg R), mul_comm (R : ℝ)] at hr
  rw [pow_add, pow_mul, ← mul_assoc]
  exact hr.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hR' (abs_nonneg _)) (by have : 0 ≤ H := zero_le_two.trans hH; positivity))

end PolySeam
end

#print axioms PolySeam.measure_transfer
