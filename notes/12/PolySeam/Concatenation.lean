module
public import PolySeam.PolynomialStream

@[expose] public section

/-! # Ordinary unpadded concatenation and finite translations -/

noncomputable section
namespace PolySeam
open Filter Topology Finset

/-- Total digit length of the first `n` words, computed separately for each word. -/
def concatLength (Q : ℕ → ℤ) (b n : ℕ) : ℕ :=
  ∑ i ∈ range n, (Nat.log b (Q (i + 1)).toNat + 1)

def concatTerm (Q : ℕ → ℤ) (b i : ℕ) : ℝ :=
  ((Q (i + 1)).toNat : ℝ) / (b : ℝ) ^ concatLength Q b (i + 1)

/-- Place the ordinary base-`b` expansion of each positive value after all preceding
words. The definition uses the actual digit lengths and assumes no monotonicity. -/
def concat (Q : ℕ → ℤ) (b : ℕ) : ℝ := ∑' i, concatTerm Q b i

theorem concatTerm_summable (Q : ℕ → ℤ) (b : ℕ) (hb : 1 < b) :
    Summable (concatTerm Q b) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hgeom := summable_geometric_of_lt_one (by positivity : 0 ≤ (b : ℝ)⁻¹)
    (inv_lt_one_of_one_lt₀ hb')
  apply Summable.of_nonneg_of_le (fun i => by unfold concatTerm; positivity) _ hgeom
  intro i
  let n := (Q (i + 1)).toNat
  have hn : (n : ℝ) ≤ (b : ℝ) ^ (Nat.log b n + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self hb n).le
  have hl : i ≤ concatLength Q b i := by
    unfold concatLength
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
    exact Nat.le_add_left i _
  have he : concatLength Q b (i + 1) = concatLength Q b i + (Nat.log b n + 1) :=
    sum_range_succ _ i
  change (n : ℝ) / (b : ℝ) ^ concatLength Q b (i + 1) ≤ _
  rw [he, pow_add, inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, mul_comm (n : ℝ)]
  exact mul_le_mul (pow_le_pow_right₀ hb'.le hl) hn (by positivity) (by positivity)

/-- A translation of the input sequence removes a rational prefix and a nonzero
rational scale, for all radices and all finite shifts. -/
theorem concat_shift (Q : ℕ → ℤ) (b L : ℕ) (hb : 1 < b) :
    ∃ α β : ℚ, β ≠ 0 ∧ concat Q b =
      (α : ℝ) + (β : ℝ) * concat (fun n => Q (n + L)) b := by
  let R := fun n => Q (n + L)
  let β := ((b : ℚ) ^ concatLength Q b L)⁻¹
  have hb' : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have hh (i : ℕ) : concatLength Q b (i + L) = concatLength Q b L + concatLength R b i := by
    unfold concatLength
    rw [Nat.add_comm i L, sum_range_add]
    congr 1
    refine sum_congr rfl ?_
    intro j _
    rw [show L + j + 1 = j + 1 + L by omega]
  have ht (i : ℕ) : concatTerm Q b (i + L) = (β : ℝ) * concatTerm R b i := by
    unfold concatTerm β R
    rw [show i + L + 1 = i + 1 + L by omega, hh, pow_add, Rat.cast_inv, Rat.cast_pow,
      Rat.cast_natCast]
    dsimp only [R]
    ring
  let α := ∑ i ∈ range L, ((Q (i + 1)).toNat : ℚ) / (b : ℚ) ^ concatLength Q b (i + 1)
  refine ⟨α, β, by unfold β; positivity, ?_⟩
  rw [concat, ← (concatTerm_summable Q b hb).sum_add_tsum_nat_add L]
  simp_rw [ht]
  rw [tsum_mul_left]
  simp only [α, R, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, concatTerm, concat]

/-- The value and digit count at the end of each constant-width block. -/
private theorem prefix_concat (Q : ℕ → ℤ) (b : ℕ) (A : ℕ → ℕ)
    (hb : 1 < b) (hA : Monotone A) (h0 : A 0 = 1)
    (hpos : ∀ n, 0 < n → 0 < Q n)
    (hlog : ∀ j n, A j ≤ n → n < A (j + 1) → Nat.log b (Q n).toNat = j) (h : ℕ) :
    concatLength Q b (A h - 1) = calendarPosition A h ∧
    (∑ i ∈ range (A h - 1), concatTerm Q b i) =
      (prefixVal Q b A h : ℝ) / (b : ℝ) ^ calendarPosition A h := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  induction h with
  | zero => simp [h0, calendarPosition, concatLength, prefixVal]
  | succ h ih =>
    have ha : 1 ≤ A h := h0 ▸ hA (Nat.zero_le h)
    have hh : A h ≤ A (h + 1) := hA (Nat.le_succ h)
    have hs (m : ℕ) (hm : m ≤ A (h + 1) - A h) :
        concatLength Q b (A h - 1 + m) = calendarPosition A h + (h + 1) * m ∧
        (∑ i ∈ range (A h - 1 + m), concatTerm Q b i) =
        (((b : ℝ) ^ (h + 1)) ^ m * (prefixVal Q b A h : ℝ) +
          (block Q (b ^ (h + 1)) (A h) m : ℝ)) /
          (b : ℝ) ^ (calendarPosition A h + (h + 1) * m) := by
      induction m with
      | zero => simpa [block] using ih
      | succ m ih' =>
        obtain ⟨hl, hv⟩ := ih' (by omega)
        have he : A h - 1 + m + 1 = A h + m := by omega
        have hlt := hlog h (A h + m) (Nat.le_add_right _ _) (by omega)
        have hl' : concatLength Q b (A h - 1 + (m + 1)) =
            calendarPosition A h + (h + 1) * (m + 1) := by
          rw [← Nat.add_assoc]
          unfold concatLength at hl ⊢
          rw [sum_range_succ, hl, he, hlt, Nat.mul_succ, Nat.add_assoc]
        refine ⟨hl', ?_⟩
        have hi : ((Q (A h + m)).toNat : ℝ) = (Q (A h + m) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (hpos (A h + m) (by omega)).le
        rw [← Nat.add_assoc, sum_range_succ, hv, concatTerm, Nat.add_assoc (A h - 1) m 1,
          hl', ← Nat.add_assoc (A h - 1) m 1, he, hi, block, Int.cast_add,
          Int.cast_mul, Int.cast_natCast, Nat.cast_pow, Nat.mul_succ,
          ← Nat.add_assoc (calendarPosition A h), pow_add (b : ℝ) (calendarPosition A h + _),
          pow_succ ((b : ℝ) ^ (h + 1)) m]
        field_simp
        ring
    specialize hs (A (h + 1) - A h) le_rfl
    rw [show A h - 1 + (A (h + 1) - A h) = A (h + 1) - 1 by omega] at hs
    rw [calendarPosition_succ, prefixVal, Int.cast_add, Int.cast_mul, Int.cast_pow,
      Int.cast_pow, Int.cast_natCast]
    exact hs

variable (P : Polynomial ℚ) (hd : 0 < P.natDegree) (hc : 0 < P.leadingCoeff)
    {b : ℕ} (hb : 1 < b) (Q : ℕ → ℤ)
    (hQ : ∀ n : ℕ, (Q n : ℚ) = P.eval (n : ℚ)) (hpos : ∀ n : ℕ, 0 < n → 0 < Q n)

/-- For increasing values the homogeneous-width blocks agree with the direct
digit definition. No inverse to the polynomial is needed. -/
theorem concat_eq_stream (hm : MonotoneOn Q (Set.Ici 1)) :
    concat Q b = (polynomialStream P hd hc hb Q hQ hpos).x := by
  let A := polynomialThreshold P hd hc hb
  have hA : Monotone A := polynomialThreshold_mono P hd hc hb
  have h₁ : 1 ≤ P.eval 1 := by
    have h := hQ 1
    rw [Nat.cast_one] at h
    rw [← h]
    exact_mod_cast (show (1 : ℤ) ≤ Q 1 from hpos 1 zero_lt_one)
  have h0 : A 0 = 1 := polynomialThreshold_zero P hd hc hb h₁
  have ha (h : ℕ) : 0 < A h := polynomialThreshold_pos P hd hc hb h
  have hge (j n : ℕ) (h : A j ≤ n) : (b : ℤ) ^ j ≤ Q n := by
    have he := polynomialThreshold_spec P hd hc hb j
    rw [← hQ] at he
    exact le_trans (by exact_mod_cast he : (b : ℤ) ^ j ≤ Q (A j))
      (hm (ha j) ((ha j).trans_le h) h)
  have hlog (j n : ℕ) (hl : A j ≤ n) (hu : n < A (j + 1)) :
      Nat.log b (Q n).toNat = j := by
    have hn := (ha j).trans_le hl
    have hlt := polynomialThreshold_min P hd hc hb (j + 1) n hn hu
    rw [← hQ] at hlt
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · exact (Int.le_toNat (hpos n hn).le).mpr (by exact_mod_cast hge j n hl)
    · exact (Int.toNat_lt (hpos n hn).le).mpr (by exact_mod_cast hlt)
  have hlarge : Tendsto (fun h => A h - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    have ht := tendsto_pow_atTop_atTop_of_one_lt hb
    filter_upwards [ht.eventually (eventually_gt_atTop (Q (n + 1)).toNat)] with h hh
    have hn : ¬ A h ≤ n + 1 := by
      intro hle
      have hu := (Int.toNat_lt (hpos (n + 1) (Nat.succ_pos n)).le).mp hh
      exact (not_lt_of_ge (by exact_mod_cast hge h (n + 1) hle)) hu
    omega
  have ht := (concatTerm_summable Q b hb).hasSum.tendsto_sum_nat.comp hlarge
  have hcst : Tendsto (fun h => (prefixVal Q b A h : ℝ) / (b : ℝ) ^ calendarPosition A h)
      atTop (𝓝 (concat Q b)) := ht.congr (fun h => (prefix_concat Q b A hb hA h0 hpos hlog h).2)
  exact tendsto_nhds_unique hcst (polynomial_prefix_limit P hd hc hb Q hQ hpos)

include hc hQ in
theorem eventual_positive_differences (k : ℕ) (hk : k ≤ P.natDegree) :
    ∃ L : ℕ, ∀ n ≥ L, 0 < fdiff k Q n := by
  induction hk using Nat.decreasingInduction with
  | self =>
    refine ⟨0, fun n _ => ?_⟩
    have hx := fdiff_cast_poly P Q hQ P.natDegree n
    rw [P.fwdDiff_iter_degree_eq_factorial, Pi.smul_apply, Pi.natCast_apply,
      smul_eq_mul] at hx
    have ht : (0 : ℚ) < fdiff P.natDegree Q n := by
      rw [hx]
      exact mul_pos hc (Nat.cast_pos.mpr (Nat.factorial_pos _))
    exact_mod_cast ht
  | of_succ k _ ih =>
    obtain ⟨L, hL⟩ := ih
    have hg (n : ℕ) (hn : L ≤ n) :
        fdiff k Q L + (n : ℤ) - (L : ℤ) ≤ fdiff k Q n := by
      induction n, hn using Nat.le_induction with
      | base => omega
      | succ n hn ih =>
        have ht := hL n hn
        rw [fdiff_succ] at ht
        omega
    refine ⟨L + (-(fdiff k Q L)).toNat + 1, ?_⟩
    intro n hn
    have hi := hg n (by omega)
    omega

include hd hc hQ in
/-- Positive leading coefficient forces eventual increase by descending through
integer differences. Each positive integer difference is at least one. -/
theorem polynomial_eventually_mono :
    ∃ L : ℕ, Monotone (fun n => Q (n + L)) := by
  obtain ⟨L, hL⟩ := eventual_positive_differences P hc Q hQ 1 hd
  refine ⟨L, monotone_nat_of_le_succ ?_⟩
  intro n
  have hh := hL (n + L) (Nat.le_add_left _ _)
  rw [fdiff_succ, fdiff_zero, fdiff_zero] at hh
  change Q (n + L) ≤ Q (n + 1 + L)
  rw [Nat.add_right_comm n 1 L]
  exact (sub_pos.mp hh).le

include hd hc hb hQ hpos in
/-- Every positive integer-valued rational polynomial gives an affine rational
image of a stream, with its own degree and exact leading coefficient retained.
Monotonicity on the first few inputs is not assumed. -/
theorem concat_affine_stream :
    ∃ (s : Stream b) (α β : ℚ), β ≠ 0 ∧ concat Q b = (α : ℝ) + (β : ℝ) * s.x ∧
      s.d = P.natDegree ∧ s.w = lead b P.natDegree (P.leadingCoeff : ℝ) ∧
      s.m = second b P.natDegree (P.leadingCoeff : ℝ) := by
  obtain ⟨L, hm⟩ := polynomial_eventually_mono P hd hc Q hQ
  obtain ⟨α, β, hβ, he⟩ := concat_shift Q b L hb
  let R := P.comp (Polynomial.X + Polynomial.C (L : ℚ))
  let V := fun n => Q (n + L)
  have hd' : R.natDegree = P.natDegree := by
    unfold R
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have hc' : R.leadingCoeff = P.leadingCoeff := by
    unfold R
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; decide),
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
  have hR : 0 < R.natDegree := hd'.symm ▸ hd
  have hC : 0 < R.leadingCoeff := hc'.symm ▸ hc
  have hV (n : ℕ) : (V n : ℚ) = R.eval (n : ℚ) := by
    unfold R V
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      hQ, Nat.cast_add]
  have hv (n : ℕ) (hn : 0 < n) : 0 < V n := hpos (n + L) (by omega)
  refine ⟨polynomialStream R hR hC hb V hV hv, α, β, hβ, ?_, hd', ?_, ?_⟩
  · rw [he, concat_eq_stream R hR hC hb V hV hv (hm.monotoneOn _)]
  · change lead b R.natDegree (R.leadingCoeff : ℝ) = _
    rw [hd', hc']
  · change second b R.natDegree (R.leadingCoeff : ℝ) = _
    rw [hd', hc']

/-- Translation by one moves the first positive index to zero, without asking
the user for any condition on the arbitrary value `Q 0`. -/
private theorem translate_one
    (hQpos : ∀ n : ℕ, 0 < n → (Q n : ℚ) = P.eval (n : ℚ)) :
    ∃ R : Polynomial ℚ, R.natDegree = P.natDegree ∧ R.leadingCoeff = P.leadingCoeff ∧
      ∀ n : ℕ, (Q (n + 1) : ℚ) = R.eval (n : ℚ) := by
  refine ⟨P.comp (Polynomial.X + Polynomial.C 1), ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  · rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; decide),
      Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
  · intro n
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      hQpos _ (Nat.succ_pos n), Nat.cast_succ]

variable (hQpos : ∀ n : ℕ, 0 < n → (Q n : ℚ) = P.eval (n : ℚ))
    (hVal : ∀ n : ℕ, 0 < n → 0 < Q n)

include hd hQpos hVal in
theorem polynomial_leadingCoeff_pos : 0 < P.leadingCoeff := by
  obtain ⟨R, _, hC, hR⟩ := translate_one P Q hQpos
  by_contra! hle
  have hn := Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hd)
  have hneg : 0 < (-R).leadingCoeff := by
    rw [Polynomial.leadingCoeff_neg, hC]
    exact neg_pos.mpr (lt_of_le_of_ne hle hn)
  have he (n : ℕ) : ((-(Q (n + 1)) : ℤ) : ℚ) = (-R).eval (n : ℚ) := by
    rw [Int.cast_neg, Polynomial.eval_neg, hR]
  obtain ⟨L, hL⟩ := eventual_positive_differences (-R) hneg (fun n => -Q (n + 1)) he 0
    (Nat.zero_le _)
  have h := hL L le_rfl
  rw [fdiff_zero] at h
  exact (not_lt_of_ge (neg_nonpos.mpr (hVal _ (Nat.succ_pos L)).le)) h

include hd hb hQpos hVal in
/-- Normal form with just the degree and the positive integer values assumed.
All indices in the two input hypotheses are strictly positive. -/
theorem concat_affine_stream_pos :
    ∃ (s : Stream b) (α β : ℚ), β ≠ 0 ∧ concat Q b = (α : ℝ) + (β : ℝ) * s.x ∧
      s.d = P.natDegree ∧ s.w = lead b P.natDegree (P.leadingCoeff : ℝ) ∧
      s.m = second b P.natDegree (P.leadingCoeff : ℝ) := by
  have hC := polynomial_leadingCoeff_pos P hd Q hQpos hVal
  obtain ⟨R, hdR, hcR, hR⟩ := translate_one P Q hQpos
  have hrd : 0 < R.natDegree := hdR.symm ▸ hd
  have hrc : 0 < R.leadingCoeff := hcR.symm ▸ hC
  obtain ⟨s, α, β, hβ, he, hd', hw, hm⟩ := concat_affine_stream R hrd hrc hb
    (fun n => Q (n + 1)) hR (fun n _ => hVal _ (Nat.succ_pos n))
  obtain ⟨a, c, hn, hshift⟩ := concat_shift Q b 1 hb
  rw [hdR, hcR] at hw hm
  refine ⟨s, a + c * α, c * β, mul_ne_zero hn hβ, ?_, hd'.trans hdR, hw, hm⟩
  rw [hshift, he, Rat.cast_add, Rat.cast_mul, Rat.cast_mul]
  ring

end PolySeam
end

#print axioms PolySeam.concatTerm_summable
#print axioms PolySeam.concat_shift
#print axioms PolySeam.concat_eq_stream
#print axioms PolySeam.polynomial_eventually_mono
#print axioms PolySeam.concat_affine_stream
#print axioms PolySeam.polynomial_leadingCoeff_pos
#print axioms PolySeam.concat_affine_stream_pos
