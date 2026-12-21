module
public import Jose.EvalDefs

@[expose] public section

/-! Radix arithmetic for a finite polynomial with a unique isolated word. -/

noncomputable section
open MvPolynomial Finset
namespace Jose

private theorem wt_expansion {ι : Type} (a : ι → ℕ → ℕ)
    (t : (ι × ℕ) →₀ ℕ) :
    wt a (toWord t) = ∑ i ∈ t.support, a i.1 i.2 * t i := by
  simp only [wt, toWord, Finsupp.toMultiset_apply, Finsupp.sum]
  rw [← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.sum_sum]
  simp [Multiset.map_nsmul, Multiset.sum_nsmul, mul_comm]

private theorem eval_F {ι : Type} (a : ι → ℕ → ℕ)
    (R : MvPolynomial (ι × ℕ) ℤ) (B : ℕ) :
    MvPolynomial.aeval (fun v : ι × ℕ => (1/(B:ℝ)) ^ (a v.1 v.2)) R =
    ∑ t ∈ R.support, (R.coeff t : ℝ) / (B:ℝ) ^ wt a (toWord t) := by
  rw [aeval_def, eval₂_eq]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [wt_expansion]
  simp only [← pow_mul, ← Finset.prod_pow_eq_pow_sum]
  simp [div_eq_mul_inv]

private theorem low_q_power {q : ℝ} {K n f : ℕ} (hq : 0 < q) (hq1 : q < 1)
    (hpow : q ^ (2*(K+1)) = 1/2) (hf : f ≤ (K+1)*(2*n)) :
    1 ≤ q^f * 2^n := by
  calc
    1 = q^((K+1)*(2*n)) * 2^n := by
      rw [show (K+1)*(2*n) = 2*(K+1)*n by ring, pow_mul, hpow,
        ← mul_pow, one_div, inv_mul_cancel₀ (by norm_num), one_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le hq1.le hf) (by positivity)

private theorem high_q_power {q B : ℝ} {K n f e : ℕ} (hB : 2 ≤ B)
    (hq : 0 < q) (hq1 : q < 1) (hpow : q ^ (2*(K+1)) = 1/2)
    (hf : f ≤ K*(2*n)) (he : f + 2*n ≤ e) :
    B^(2*n) ≤ q^e * 2^n * B^(e-f) := by
  have hqB : 1 ≤ q * B := by
    have hq' := pow_le_pow_of_le_one hq.le hq1.le (by omega : 1 ≤ 2*(K+1))
    rw [pow_one, hpow] at hq'
    nlinarith
  have hB0 : 0 < B := by linarith
  let t := e-(f+2*n)
  have h1 := low_q_power hq hq1 hpow (show f + 2*n ≤ (K+1)*(2*n) by
    rw [Nat.add_mul, one_mul]; omega)
  have h2 : 1 ≤ (q*B)^t := one_le_pow₀ hqB
  calc
    B^(2*n) ≤ B^(2*n) * ((q^(f+2*n) * 2^n) * (q*B)^t) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h1 h2)
    _ = q^e * 2^n * B^(e-f) := by
      rw [show e-f = 2*n+t by unfold t; omega, pow_add, mul_pow]
      conv_rhs => rw [show e = f+2*n+t by unfold t; omega, pow_add]
      ring


private theorem scaled_gap (m u : ℤ) {x r : ℝ} (hx : 0 ≤ x)
    (hu : u ≠ 0) (hstep : 2 * |(u:ℝ)| ≤ x) (hr : |r| ≤ 1 / 2) :
    1 / 2 ≤ |(m : ℝ) * x + (u:ℝ) + r| := by
  have hu1 : (1:ℝ) ≤ |(u:ℝ)| := by exact_mod_cast Int.one_le_abs hu
  have hu' : |(u:ℝ)| ≤ |(m:ℝ)*x + (u:ℝ)| := by
    by_cases hz : m = 0
    · simp [hz]
    have hm : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    have hm' : x ≤ |(m : ℝ) * x| := by
      rw [abs_mul, abs_of_nonneg hx]
      exact le_mul_of_one_le_left hx hm
    have ht := abs_add_le ((m : ℝ) * x + u) (-(u:ℝ))
    rw [add_neg_cancel_right, abs_neg] at ht
    linarith
  have ht := abs_add_le ((m : ℝ) * x + u + r) (-r)
  rw [add_neg_cancel_right, abs_neg] at ht
  linarith

private theorem split_position (c : ℤ) (e B f g : ℕ) (hB : 0 < B) (hg : 0 < g)
    (hgap : e = f ∨ e + g ≤ f ∨ f + g ≤ e) :
    (B:ℝ) ^ f * ((c:ℝ) / (B:ℝ) ^ e) =
      (↑(if e + g ≤ f then c * (B : ℤ) ^ (f - (e + g)) else 0) : ℝ) * (B:ℝ) ^ g +
      (if e = f then (c : ℝ) else 0) +
      (if f + g ≤ e then (c : ℝ) / (B:ℝ) ^ (e - f) else 0) := by
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  rcases hgap with he | he | he
  · rw [ite_eq_right (by omega : ¬ e + g ≤ f), ite_eq_left he,
      ite_eq_right (by omega : ¬ f + g ≤ e), he]
    simp only [Int.cast_zero, zero_mul, zero_add, add_zero]
    field_simp
  · rw [ite_eq_left he, ite_eq_right (by omega : e ≠ f),
      ite_eq_right (by omega : ¬ f + g ≤ e)]
    simp only [add_zero]
    push_cast
    rw [pow_sub₀ (B:ℝ) hB'.ne' he, pow_add]
    field_simp
  · rw [ite_eq_right (by omega : ¬ e + g ≤ f), ite_eq_right (by omega : e ≠ f),
      ite_eq_left he]
    simp only [Int.cast_zero, zero_mul, zero_add]
    rw [pow_sub₀ (B:ℝ) hB'.ne' (by omega : f ≤ e)]
    field_simp

private theorem sum_gap {I : Type} (s : Finset I) (c : I → ℤ) (e : I → ℕ) (B K n : ℕ)
    (hB : 2 ≤ B) (hn : 1 ≤ n) (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (hpow : q ^ (2*(K+1)) = 1/2) (z : I) (hz : z ∈ s) (hne : c z ≠ 0)
    (hf : e z ≤ K * (2*n))
    (hgap : ∀ i ∈ s, i ≠ z → 2*n ≤ Nat.dist (e z) (e i))
    (hcost : 4 * (∑ i ∈ s, |(c i : ℝ)| * q ^ e i) ≤ (2:ℝ)^n) :
    1 / (2 * (B:ℝ) ^ (K * (2*n))) ≤ |∑ i ∈ s, (c i : ℝ) / (B:ℝ) ^ e i| := by
  classical
  let f := e z
  let g := 2*n
  let m (i : I) : ℤ := if e i + g ≤ f then c i * (B:ℤ)^(f - (e i + g)) else 0
  let u (i : I) : ℝ := if e i = f then (c i : ℝ) else 0
  let r (i : I) : ℝ := if f + g ≤ e i then (c i : ℝ) / (B:ℝ)^(e i - f) else 0
  let M := ∑ i ∈ s, |(c i : ℝ)| * q ^ e i
  have hB' : (2:ℝ) ≤ (B:ℝ) := by exact_mod_cast hB
  have hB0 : (0:ℝ) < (B:ℝ) := by linarith
  have hu : ∑ i ∈ s, u i = (c z : ℝ) := by
    rw [Finset.sum_eq_single_of_mem z hz]
    · simp only [u, f, ite_true]
    · intro i hi hi'
      have h := hgap i hi hi'
      unfold Nat.dist at h
      exact ite_eq_right (by unfold f; omega)
  have hscale : 4 * (M * 2^n) ≤ (B:ℝ)^g := by
    rw [← mul_assoc]
    calc
      _ ≤ (2:ℝ)^n * 2^n := mul_le_mul_of_nonneg_right hcost (by positivity)
      _ = (2:ℝ)^g := by unfold g; rw [two_mul, pow_add]
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hB' _
  have hstep : 2 * |(c z : ℝ)| ≤ (B:ℝ)^g := by
    have hM : |(c z : ℝ)| * q^f ≤ M :=
      Finset.single_le_sum (f := fun i => |(c i : ℝ)| * q ^ e i)
        (fun _ _ => by positivity) hz
    have hqf := low_q_power hq hq1 hpow (show f ≤ (K+1)*(2*n) by
      rw [Nat.add_mul, one_mul]; unfold f; omega)
    have hcm : |(c z : ℝ)| ≤ M * 2^n := by
      calc
        _ ≤ |(c z : ℝ)| * (q^f * 2^n) := le_mul_of_one_le_right (abs_nonneg _) hqf
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hM (by positivity)
    linarith [abs_nonneg (c z : ℝ)]
  have hr : |∑ i ∈ s, r i| ≤ 1/2 := by
    have hh : (∑ i ∈ s, |r i|) * (B:ℝ)^g ≤ M * 2^n := by
      unfold M
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      unfold r
      split
      next h =>
        rw [abs_div, abs_of_pos (by positivity : 0 < (B:ℝ)^(e i - f)),
          div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have hbound := high_q_power hB' hq hq1 hpow hf h
        calc
          _ ≤ |(c i : ℝ)| * (q^(e i) * 2^n * (B:ℝ)^(e i - f)) :=
            mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
          _ = _ := by ring
      next => rw [abs_zero, zero_mul]; positivity
    refine (abs_sum_le_sum_abs r s).trans ?_
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (B:ℝ)^g by positivity)
    linarith [show 0 < (B:ℝ)^g by positivity]
  have hsplit : (B:ℝ)^f * (∑ i ∈ s, (c i : ℝ) / (B:ℝ) ^ e i) =
      ((↑(∑ i ∈ s, m i) : ℝ) * (B:ℝ)^g + (c z : ℝ) + ∑ i ∈ s, r i) := by
    rw [← hu, mul_sum, Int.cast_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => split_position _ _ _ _ _ (by omega)
      (by unfold g; omega) ?_
    by_cases h : i = z
    · exact Or.inl (congrArg e h)
    have hd := hgap i hi h
    unfold Nat.dist at hd
    unfold f g
    omega
  have hs := scaled_gap (∑ i ∈ s, m i) (c z) (by positivity : 0 ≤ (B:ℝ)^g) hne hstep hr
  rw [← hsplit, abs_mul, abs_of_pos (by positivity : 0 < (B:ℝ)^f)] at hs
  have hb := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ (B:ℝ)) hf
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_right hb (abs_nonneg (∑ i ∈ s, (c i : ℝ) / (B:ℝ) ^ e i))
  unfold f at hs
  linarith

/-- Scale the cut so the prefix is a multiple of B^(2n), the centre is a
nonzero integer of modulus at most B^(2n)/4, and the tail has modulus ≤ 1/2. -/
theorem finite_gap {ι : Type} [DecidableEq ι] (a : ι → ℕ → ℕ) (B K n : ℕ)
    (hB : 2 ≤ B) (hn : 1 ≤ n) (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (hpow : q ^ (2*(K+1)) = 1/2)
    (R : MvPolynomial (ι × ℕ) ℤ) (w : Multiset (ι × ℕ))
    (hw : wt a w ≤ K * (2*n)) (hprot : Protected a (2*n) w)
    (hdeg : R.totalDegree ≤ w.card) (hne : R.coeff w.toFinsupp ≠ 0)
    (hcost : 4 * mass a q R ≤ (2:ℝ)^n) :
    1 / (2 * (B:ℝ) ^ (K * (2*n))) ≤
      |MvPolynomial.aeval (fun v : ι × ℕ => (1/(B:ℝ)) ^ (a v.1 v.2)) R| := by
  rw [eval_F]
  have hword : toWord w.toFinsupp = w := Multiset.toFinsupp_toMultiset w
  refine sum_gap R.support R.coeff (fun t => wt a (toWord t)) B K n hB hn q hq hq1 hpow
    w.toFinsupp (MvPolynomial.mem_support_iff.mpr hne) hne ?_ ?_ hcost
  · rwa [hword]
  · intro t ht hne'
    rw [hword]
    apply hprot
    · rw [toWord, Finsupp.card_toMultiset]
      exact (MvPolynomial.le_totalDegree ht).trans hdeg
    · exact fun he => hne' (Finsupp.toMultiset_eq_iff.mp he)

end Jose
