module

public import PolySeam.MeasureTransfer

@[expose] public section

/-! # An explicit exponent for transfer through rational affine maps

A factorial clears all rational denominators at once. We expand a monomial
as a word of length at most the degree cap. At each letter, each new
coefficient is a sum of just two multiples of old coefficients. This gives
a uniform bound independent of the particular polynomial and of its support.
-/

namespace PolySeam
open Finset MvPolynomial

/-- Power of the height sufficient to bound one cleared affine factor. -/
def transferScale (B : ℕ) : ℕ := 1 + B * B + B

/-- Exponent after removing the rational affine substitutions. -/
def transferK (B D K : ℕ) : ℕ :=
  transferScale B * D + ((D + 1) * B + (1 + transferScale B * D)) * K

theorem transferK_mono {B D K B' D' K' : ℕ} (hB : B ≤ B') (hD : D ≤ D') (hK : K ≤ K') :
    transferK B D K ≤ transferK B' D' K' := by
  unfold transferK transferScale
  gcongr

noncomputable section
variable {ι : Type}

private def asWord (m : ι →₀ ℕ) : List ι := m.toMultiset.toList

private theorem asWord_prod {R : Type} [CommMonoid R] (y : ι → R) (m : ι →₀ ℕ) :
    ((asWord m).map y).prod = m.prod (fun i n => y i ^ n) := by
  rw [asWord, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
    Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index pow_zero pow_add]

private theorem asWord_length {P : MvPolynomial ι ℤ} {D : ℕ} (hd : P.totalDegree ≤ D)
    {m : ι →₀ ℕ} (hm : m ∈ P.support) : (asWord m).length ≤ D := by
  rw [asWord, Multiset.length_toList, Finsupp.card_toMultiset]
  exact (le_totalDegree hm).trans hd

/-- Count the monomials using the coordinate box from zero through D. -/
theorem support_card_le_box [Fintype ι] {P : MvPolynomial ι ℤ} {D : ℕ}
    (hd : P.totalDegree ≤ D) : P.support.card ≤ (D+1) ^ Fintype.card ι := by
  classical
  have hv (m : ↥P.support) (i : ι) : m.val i ≤ D :=
    (le_degreeOf_of_mem_support i m.property).trans ((P.degreeOf_le_totalDegree i).trans hd)
  let encode (m : ↥P.support) (i : ι) : Fin (D + 1) :=
    ⟨m.val i, Nat.lt_succ_of_le (hv m i)⟩
  have hinj : Function.Injective encode := by
    intro a b he
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun he i))
  have h := Fintype.card_le_of_injective encode hinj
  rwa [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at h

private def wordBound (x : ι → ℝ) [Fintype ι] (D K : ℕ) : Prop :=
  ∀ s : Finset (List ι), s.Nonempty →
    (∀ t ∈ s, ∀ u ∈ s, t.Perm u → t = u) →
    (∀ t ∈ s, t.length ≤ D) → s.card ≤ (D+1) ^ Fintype.card ι →
    ∀ (p : List ι → ℤ) (H : ℝ), 2 ≤ H → (∀ t ∈ s, p t ≠ 0) →
      (∀ t ∈ s, |(p t : ℝ)| ≤ H) →
      1 < |∑ t ∈ s, (p t : ℝ) * (t.map x).prod| * H ^ K

private theorem polynomial_bound_of_words [Fintype ι] {x : ι → ℝ} {D K : ℕ}
    (h : wordBound x D K) (P : MvPolynomial ι ℤ) (H : ℝ)
    (hp : P ≠ 0) (hd : P.totalDegree ≤ D) (hH : 2 ≤ H)
    (hcoeff : ∀ m, |(P.coeff m : ℝ)| ≤ H) :
    1 < |aeval x P| * H ^ K := by
  classical
  let decode (t : List ι) := Multiset.toFinsupp (t : Multiset ι)
  have hinv : Function.LeftInverse decode asWord := by
    intro v
    simp only [decode, asWord, Multiset.coe_toList, Finsupp.toMultiset_toFinsupp]
  let s := P.support.image asWord
  let p (t : List ι) := P.coeff (decode t)
  have hperm (t) (ht : t ∈ s) (u) (hu : u ∈ s) (he : t.Perm u) : t = u := by
    obtain ⟨v, _, rfl⟩ := mem_image.mp ht
    obtain ⟨w, _, rfl⟩ := mem_image.mp hu
    have ha : decode (asWord v) = decode (asWord w) :=
      congrArg (fun m : Multiset ι => Multiset.toFinsupp m) (Multiset.coe_eq_coe.mpr he)
    rw [hinv v, hinv w] at ha
    exact congrArg asWord ha
  have hlen (t) (ht : t ∈ s) : t.length ≤ D := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    exact asWord_length hd hv
  have hne (t) (ht : t ∈ s) : p t ≠ 0 := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    unfold p
    rw [hinv v]
    exact mem_support_iff.mp hv
  have he : aeval x P = ∑ t ∈ s, (p t : ℝ) * (t.map x).prod := by
    unfold s
    rw [sum_image hinv.injective.injOn]
    conv_lhs => rw [P.as_sum, map_sum]
    refine sum_congr rfl ?_
    intro m _
    unfold p
    rw [hinv m, asWord_prod, aeval_monomial]
    rfl
  rw [he]
  exact h s ((support_nonempty.mpr hp).image _) hperm hlen
    (card_image_le.trans (support_card_le_box hd)) p H hH hne (fun t _ => hcoeff (decode t))

private def integralFactor (B : ℕ) (a : ℚ) : ℤ :=
  ((B.factorial / a.den : ℕ) : ℤ) * a.num

private theorem integralFactor_eq {B : ℕ} {a : ℚ} (ha : a.den ≤ B) :
    (integralFactor B a : ℚ) = (B.factorial : ℚ) * a := by
  rw [integralFactor, Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num, ← mul_assoc,
    ← Nat.cast_mul, Nat.div_mul_cancel (Nat.dvd_factorial a.den_pos ha)]

private theorem integralFactor_bound {B : ℕ} {a : ℚ} (ha : a.num.natAbs ≤ B) :
    |(integralFactor B a : ℝ)| ≤ (B.factorial : ℝ) * B := by
  have hn : |(a.num : ℝ)| ≤ (B : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast ha
  rw [integralFactor, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul (by exact_mod_cast Nat.div_le_self _ _) hn (abs_nonneg _) (Nat.cast_nonneg _)

private theorem nat_le_height_pow (n : ℕ) {H : ℝ} (hH : 2 ≤ H) : (n : ℝ) ≤ H ^ n :=
  (show (n : ℝ) ≤ (2 : ℝ) ^ n by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le).trans
    (pow_le_pow_left₀ zero_le_two hH _)

private theorem scaled_factorial (B : ℕ) {H : ℝ} (hH : 2 ≤ H) :
    (B.factorial : ℝ) ≤ H ^ (B * B) := by
  rw [pow_mul]
  exact (show (B.factorial : ℝ) ≤ (B : ℝ) ^ B by exact_mod_cast Nat.factorial_le_pow B).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg B) (nat_le_height_pow B hH) _)

private theorem scaled_pair {B : ℕ} {a c : ℚ} {H : ℝ} (hH : 2 ≤ H)
    (ha : a.num.natAbs ≤ B) (hc : c.num.natAbs ≤ B) :
    |(integralFactor B a : ℝ)| + |(integralFactor B c : ℝ)| ≤ H ^ transferScale B := by
  have hH₀ := zero_le_two.trans hH
  have h := add_le_add (integralFactor_bound ha) (integralFactor_bound hc)
  refine h.trans ?_
  rw [transferScale, pow_add, pow_add, pow_one, ← two_mul, ← mul_assoc]
  exact mul_le_mul (mul_le_mul hH (scaled_factorial B hH) (Nat.cast_nonneg _) hH₀)
    (nat_le_height_pow B hH) (Nat.cast_nonneg _) (by positivity)

private def wordPoly (a c : ι → ℤ) (w : List ι) : MvPolynomial ι ℤ :=
  (w.map (fun i => C (a i) + C (c i) * X i)).prod

private theorem wordPoly_cons (a c : ι → ℤ) (i : ι) (w : List ι) :
    wordPoly a c (i :: w) = (C (a i) + C (c i) * X i) * wordPoly a c w := by
  simp [wordPoly]

private theorem wordPoly_degree (a c : ι → ℤ) (w : List ι) :
    (wordPoly a c w).totalDegree ≤ w.length := by
  induction w with
  | nil => simp [wordPoly]
  | cons i w ih =>
    rw [wordPoly_cons, List.length_cons, add_comm w.length]
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ih)
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_C]; exact zero_le_one
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])

private theorem wordPoly_height (a c : ι → ℤ) {T : ℝ} (hT : 0 ≤ T)
    (hac : ∀ i, |(a i : ℝ)| + |(c i : ℝ)| ≤ T)
    (w : List ι) (m : ι →₀ ℕ) : |((wordPoly a c w).coeff m : ℝ)| ≤ T ^ w.length := by
  classical
  induction w generalizing m with
  | nil =>
    rw [wordPoly, List.map_nil, List.prod_nil, coeff_one]
    split <;> simp
  | cons i w ih =>
    rw [wordPoly_cons, add_mul, mul_assoc, AddMonoidAlgebra.coeff_add, add_apply,
      coeff_C_mul, coeff_C_mul, coeff_X_mul',
      Int.cast_add, Int.cast_mul, Int.cast_mul, List.length_cons, pow_succ']
    have h₁ : |((if i ∈ m.support then (wordPoly a c w).coeff (m - Finsupp.single i 1)
        else 0 : ℤ) : ℝ)| ≤ T ^ w.length := by
      split
      · exact ih _
      · rw [Int.cast_zero, abs_zero]
        exact pow_nonneg hT _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih m) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (hac i) (pow_nonneg hT _))

private theorem wordPoly_eval {R : Type} [CommRing R] (a c : ι → ℤ) (W : ℕ)
    (y z : ι → R) (he : ∀ i, (a i : R) + (c i : R) * y i = (W : R) * z i)
    (w : List ι) :
    aeval y (wordPoly a c w) = (W : R) ^ w.length * (w.map z).prod := by
  induction w with
  | nil => simp [wordPoly]
  | cons i w ih =>
    rw [wordPoly_cons, map_mul, map_add, map_mul, aeval_C, aeval_C, aeval_X, ih,
      List.length_cons, List.map_cons, List.prod_cons, pow_succ]
    change ((a i : R) + (c i : R) * y i) * _ = _
    rw [he]
    ring

private def cleared (W D : ℕ) (a c : ι → ℤ) (P : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ m ∈ P.support, C (P.coeff m * (W : ℤ) ^ (D - (asWord m).length)) * wordPoly a c (asWord m)

private theorem cleared_degree {D : ℕ} (W : ℕ) (a c : ι → ℤ) {P : MvPolynomial ι ℤ}
    (hd : P.totalDegree ≤ D) : (cleared W D a c P).totalDegree ≤ D := by
  apply totalDegree_finsetSum_le
  intro m hm
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (wordPoly_degree a c (asWord m)).trans (asWord_length hd hm)

private theorem cleared_eval {R : Type} [CommRing R] {D : ℕ} (W : ℕ) (a c : ι → ℤ)
    (y z : ι → R) (he : ∀ i, (a i : R) + (c i : R) * y i = (W : R) * z i)
    {P : MvPolynomial ι ℤ} (hd : P.totalDegree ≤ D) :
    aeval y (cleared W D a c P) = (W : R) ^ D * aeval z P := by
  conv_rhs => rw [P.as_sum, map_sum, mul_sum]
  rw [cleared, map_sum]
  refine sum_congr rfl ?_
  intro m hm
  rw [map_mul, aeval_C, wordPoly_eval a c W y z he, aeval_monomial, asWord_prod, map_mul,
    map_pow, map_natCast]
  have hpow := congrArg (fun t => (W : R) ^ t) (Nat.sub_add_cancel (asWord_length hd hm))
  rw [pow_add] at hpow
  rw [← hpow]
  ring

private theorem cleared_ne_zero {D B : ℕ} (a c : ι → ℚ)
    (hc : ∀ i, c i ≠ 0) (ha' : ∀ i, (a i).den ≤ B) (hc' : ∀ i, (c i).den ≤ B)
    {P : MvPolynomial ι ℤ} (hp : P ≠ 0) (hd : P.totalDegree ≤ D) :
    cleared B.factorial D (fun i => integralFactor B (a i))
      (fun i => integralFactor B (c i)) P ≠ 0 := by
  let y (i : ι) : MvPolynomial ι ℚ := C ((c i)⁻¹) * (X i - C (a i))
  let z (i : ι) : MvPolynomial ι ℚ := X i
  have he (i) :
      (integralFactor B (a i) : MvPolynomial ι ℚ) +
        (integralFactor B (c i) : MvPolynomial ι ℚ) * y i = (B.factorial : MvPolynomial ι ℚ) * z i := by
    have h₁ := congrArg (C : ℚ →+* MvPolynomial ι ℚ) (integralFactor_eq (ha' i))
    have h₂ := congrArg (C : ℚ →+* MvPolynomial ι ℚ) (integralFactor_eq (hc' i))
    rw [map_intCast, map_mul, map_natCast] at h₁ h₂
    rw [h₁, h₂, mul_assoc, ← mul_add]
    unfold y z
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (hc i), C_1, one_mul, add_sub_cancel]
  have hz : (aeval z : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial ι ℚ).toRingHom =
      MvPolynomial.map (Int.castRingHom ℚ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C, map_C,
        Int.coe_castRingHom, map_intCast]
      rfl
    · intro i
      simp [z]
  have hn : aeval z P ≠ 0 := by
    change (aeval z : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial ι ℚ).toRingHom P ≠ 0
    rw [hz]
    exact (map_ne_zero_iff _ (map_injective _ (show Function.Injective (Int.castRingHom ℚ)
      from Int.cast_injective))).mpr hp
  intro hzero
  have h := cleared_eval B.factorial _ _ y z he hd
  rw [hzero, map_zero] at h
  exact mul_ne_zero (pow_ne_zero D (Nat.cast_ne_zero.mpr (Nat.factorial_pos B).ne')) hn h.symm

private theorem cleared_height [Fintype ι] {D B W : ℕ} (a c : ι → ℤ)
    {P : MvPolynomial ι ℤ} {H T : ℝ} (hH : 2 ≤ H) (hT : 0 ≤ T)
    (hW : (W : ℝ) ≤ T) (hac : ∀ i, |(a i : ℝ)| + |(c i : ℝ)| ≤ T)
    (hcard : Fintype.card ι ≤ B) (hd : P.totalDegree ≤ D)
    (hcoeff : ∀ m, |(P.coeff m : ℝ)| ≤ H) (m : ι →₀ ℕ) :
    |((cleared W D a c P).coeff m : ℝ)| ≤ H ^ ((D + 1) * B) * (H * T ^ D) := by
  have hH₀ := zero_le_two.trans hH
  have hsize : (P.support.card : ℝ) ≤ H ^ ((D + 1) * B) := by
    rw [pow_mul]
    have hbox := (support_card_le_box hd).trans (Nat.pow_le_pow_right (Nat.succ_pos D) hcard)
    refine le_trans (Nat.cast_le.mpr hbox) ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (nat_le_height_pow _ hH) _
  rw [cleared, coeff_sum, Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right hsize (by positivity : 0 ≤ H * T ^ D))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum ?_
  intro v hv
  rw [coeff_C_mul, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul, abs_mul,
    abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) W)]
  calc
    _ ≤ H * T ^ (D - (asWord v).length) * T ^ (asWord v).length :=
      mul_le_mul (mul_le_mul (hcoeff v) (pow_le_pow_left₀ (Nat.cast_nonneg W) hW _)
        (by positivity) hH₀) (wordPoly_height a c hT hac _ m) (abs_nonneg _) (by positivity)
    _ = H * T ^ D := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (asWord_length hd hv)]

/-- A word bound with one exponent for degree at most D gives a bound
with the displayed exponent after the affine changes. B bounds both
the variable count and the numerators and denominators of their data. -/
theorem effective_transfer [Fintype ι] (x : ι → ℝ) (B D K : ℕ)
    (h : ∀ s : Finset (List ι), s.Nonempty →
      (∀ t ∈ s, ∀ u ∈ s, t.Perm u → t = u) →
      (∀ t ∈ s, t.length ≤ D) → s.card ≤ (D+1) ^ Fintype.card ι →
      ∀ (p : List ι → ℤ) (H : ℝ), 2 ≤ H → (∀ t ∈ s, p t ≠ 0) →
        (∀ t ∈ s, |(p t : ℝ)| ≤ H) →
        1 < |∑ t ∈ s, (p t : ℝ) * (t.map x).prod| * H ^ K)
    (a c : ι → ℚ) (hc : ∀ i, c i ≠ 0) (hcard : Fintype.card ι ≤ B)
    (ha : ∀ i, (a i).num.natAbs ≤ B ∧ (a i).den ≤ B)
    (hc' : ∀ i, (c i).num.natAbs ≤ B ∧ (c i).den ≤ B) :
    ∀ (P : MvPolynomial ι ℤ) (H : ℝ), P ≠ 0 → P.totalDegree ≤ D → 2 ≤ H →
      (∀ m, |(P.coeff m : ℝ)| ≤ H) →
      1 < |MvPolynomial.aeval (fun i => (a i : ℝ) + (c i : ℝ) * x i) P| *
        H ^ transferK B D K := by
  intro P H hp hd hH hcoeff
  let a' (i) := integralFactor B (a i)
  let c' (i) := integralFactor B (c i)
  let y (i) := (a i : ℝ) + (c i : ℝ) * x i
  let Q := cleared B.factorial D a' c' P
  let e := (D + 1) * B + (1 + transferScale B * D)
  have hH₀ := zero_le_two.trans hH
  have hH₁ := one_le_two.trans hH
  have hW : (B.factorial : ℝ) ≤ H ^ transferScale B :=
    (scaled_factorial B hH).trans (pow_le_pow_right₀ hH₁ (by unfold transferScale; omega))
  have hne : Q ≠ 0 := cleared_ne_zero a c hc (fun i => (ha i).2) (fun i => (hc' i).2) hp hd
  have hbound (m : ι →₀ ℕ) : |(Q.coeff m : ℝ)| ≤ H ^ e := by
    unfold e
    rw [pow_add, pow_add, pow_one, pow_mul H (transferScale B)]
    exact cleared_height a' c' hH (by positivity) hW
      (fun i => scaled_pair hH (ha i).1 (hc' i).1) hcard hd hcoeff m
  have he : 2 ≤ H ^ e := hH.trans (le_self_pow₀ hH₁ (by unfold e; omega))
  have hx := polynomial_bound_of_words (x := x) (D := D) (K := K) h Q _ hne
    (cleared_degree B.factorial a' c' hd) he hbound
  have heval (i : ι) : (a' i : ℝ) + (c' i : ℝ) * x i = (B.factorial : ℝ) * y i := by
    have h₁ := congrArg (algebraMap ℚ ℝ) (integralFactor_eq (ha i).2)
    have h₂ := congrArg (algebraMap ℚ ℝ) (integralFactor_eq (hc' i).2)
    rw [map_intCast, map_mul, map_natCast] at h₁ h₂
    unfold a' c' y
    rw [h₁, h₂, mul_assoc, ← mul_add]
    rfl
  unfold Q at hx
  rw [cleared_eval B.factorial a' c' x y heval hd, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg _), mul_comm ((B.factorial : ℝ) ^ D)] at hx
  change 1 < |aeval y P| * H ^ (transferScale B * D + e * K)
  rw [pow_add, pow_mul, pow_mul H e K, ← mul_assoc]
  exact hx.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hW D) (abs_nonneg _)) (by positivity))

end
end PolySeam
