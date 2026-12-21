module
public import Jose.Orbit
public import Jose.AnalyticCore

@[expose] public section

/-! # Ordinary survivor series and its derivatives at rational points

The finite prefix, including n = 0, is absorbed in a rational constant.
Every derivative introduces a polynomial weight of strictly larger degree.
-/

open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace Jose

/-- Zeroth-order terms in the backward difference that are exceptions to
the large-circle recurrence. -/
private def preErr (p n : ℕ) : ℚ :=
  (p : ℚ) - (if n ∈ Set.range (u p) then (n : ℚ) else 0) -
    ((J p n : ℚ) - J p (n-1))

private theorem preErr_vanish {p n : ℕ} (hp : 2 ≤ p) (hn : p ≤ n) :
    preErr p n = 0 := by
  apply sub_eq_zero.mpr
  have h := congrArg (fun x : ℤ => (x : ℚ)) (J_diff hp hn)
  simpa only [Int.cast_sub, Int.cast_ite, Int.cast_natCast, Int.cast_zero] using h.symm

private theorem prefixSum {p : ℕ} (hp : 2 ≤ p) (s : ℕ) (q : ℚ) :
    ∃ c : ℚ, HasSum (fun n : ℕ =>
      (preErr p n : ℝ) * (n.descFactorial s : ℝ) * (q : ℝ)^n) (c : ℝ) := by
  refine ⟨∑ n ∈ Finset.range p, preErr p n * (n.descFactorial s : ℚ) * q^n, ?_⟩
  push_cast
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  simp [preErr_vanish hp (le_of_not_gt (fun h => hn (Finset.mem_range.mpr h)))]

/-- The n-weighted falling-factorial polynomial. -/
private def jumpWeight (s : ℕ) : ℚ[X] := descPochhammer ℚ s * X

private theorem jumpDegree (s : ℕ) : (jumpWeight s).natDegree = s+1 := by
  rw [jumpWeight, natDegree_mul_X (monic_descPochhammer ℚ s).ne_zero,
    descPochhammer_natDegree]

private theorem denseToJump {p : ℕ} (hp : 2 ≤ p) (s : ℕ) {q : ℚ}
    (h0 : 0 < (q : ℝ)) (h1 : (q : ℝ) < 1) :
    ∃ c : ℚ,
      HasSum (fun k : ℕ => (↑((jumpWeight s).eval (u p k : ℚ)) : ℝ) * (q : ℝ)^(u p k))
      ((c : ℝ) - ((1 - (q : ℝ)) * fallingMoment (J p) s q -
        (q : ℝ) * s * fallingMoment (J p) (s-1) q)) := by
  obtain ⟨c, hc⟩ := prefixSum hp s q
  let f : ℕ → ℝ := fun n => (if n ∈ Set.range (u p) then (n : ℝ) else 0) *
    n.descFactorial s * (q : ℝ)^n
  have hnorm : ‖(q : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg h0.le]
  have hdom := (hasSum_descFactorial_mul_geometric_of_norm_lt_one s hnorm).mul_left (p : ℝ)
  have hf : HasSum f _ :=
    ((hdom.sub hc).sub (sum_backward (J_le p) s h0 h1)).congr_fun (by
      intro n
      simp only [f,preErr, Rat.cast_sub, apply_ite, Rat.cast_natCast, Rat.cast_zero]
      split_ifs <;> ring)
  have hg := ((u_strictMono hp).injective.hasSum_iff (f := f) (fun n hn => by
    simp only [f, ite_eq_right hn, zero_mul])).mpr hf
  refine ⟨(p : ℚ) * (s.factorial * q^s / (1-q)^(s+1)) - c, ?_⟩
  push_cast
  apply hg.congr_fun
  intro k
  simp only [jumpWeight, eval_mul, eval_X, descPochhammer_eval_eq_descFactorial,
    Rat.cast_mul, Rat.cast_natCast, Function.comp_apply, f, ite_eq_left (Set.mem_range_self k)]
  ring


/-- Triangular elimination of the lower order from the difference equation. -/
private theorem falling_transfer {p : ℕ} (hp : 2 ≤ p) (s : ℕ) {q : ℚ}
    (h0 : 0 < (q : ℝ)) (h1 : (q : ℝ) < 1) :
    ∃ (c : ℚ) (P : ℚ[X]), P.natDegree = s+1 ∧
      HasSum (fun k : ℕ => (↑(P.eval (u p k : ℚ)) : ℝ) * (q : ℝ)^(u p k))
        (fallingMoment (J p) s q - (c : ℝ)) := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    have prev : ∃ (c : ℚ) (P : ℚ[X]), P.natDegree ≤ s ∧
        HasSum (fun k : ℕ => (↑(P.eval (u p k : ℚ)) : ℝ) * (q : ℝ)^(u p k))
        ((q : ℝ) * s * fallingMoment (J p) (s-1) q - (c : ℝ)) := by
      by_cases hs : s = 0
      · exact ⟨0, 0, by simp, by simp [hs]⟩
      · obtain ⟨c,P,hP,hsum⟩ := ih (s-1) (by omega)
        have hn : q * (s : ℚ) ≠ 0 := by
          have hq : 0 < q := by exact_mod_cast h0
          positivity
        refine ⟨q*s*c, C (q*s)*P, ?_, ?_⟩
        · rw [natDegree_C_mul hn, hP]
          omega
        · rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, ← mul_sub]
          refine (hsum.mul_left ((q : ℝ)*s)).congr_fun ?_
          intro k
          rw [eval_mul, eval_C, Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, mul_assoc]
    obtain ⟨c,P,hP,hsum⟩ := prev
    obtain ⟨d,hjump⟩ := denseToJump hp s h0 h1
    have hq : q < 1 := by exact_mod_cast h1
    have hq' := sub_ne_zero.mpr hq.ne'
    have hq'' := sub_ne_zero.mpr h1.ne'
    refine ⟨(d+c)/(1-q), C ((1-q)⁻¹)*(-jumpWeight s + P), ?_, ?_⟩
    · rw [natDegree_C_mul (inv_ne_zero hq'), natDegree_add_eq_left_of_natDegree_lt,
        natDegree_neg, jumpDegree]
      rw [natDegree_neg, jumpDegree]
      omega
    · have h := (hjump.neg.add hsum).mul_left (1 - (q : ℝ))⁻¹
      convert h.congr_fun (g := fun k : ℕ =>
          (↑((C ((1-q)⁻¹)*(-jumpWeight s + P)).eval (u p k : ℚ)) : ℝ) * (q : ℝ)^(u p k))
          (fun k => by
            simp only [eval_mul, eval_C, eval_add, eval_neg, Rat.cast_mul, Rat.cast_inv,
              Rat.cast_sub, Rat.cast_one, Rat.cast_add, Rat.cast_neg]
            ring) using 1
      push_cast
      field_simp
      ring

/-- Each ordinary derivative is a rational translate of a lacunary series with
polynomial weight of exact degree one more than its order. -/
theorem josephus_transfer (p B s : ℕ) (hp : 2 ≤ p) (hB : 2 ≤ B) :
    ∃ (c : ℚ) (P : ℚ[X]), P.natDegree = s+1 ∧
      iteratedDeriv s (fun z : ℝ => ∑' n, (J p n : ℝ) * z^n) (1/(B : ℝ)) =
        (c : ℝ) + ∑' k, (↑(P.eval (u p k : ℚ)) : ℝ) * (1/(B : ℝ))^(u p k) := by
  let q : ℚ := 1/(B : ℚ)
  have hq : (q : ℝ) = 1/(B : ℝ) := by simp [q]
  have hB' : (1 : ℝ) < B := by exact_mod_cast hB
  have hz : 0 < (q : ℝ) := by rw [hq]; positivity
  have hz' : (q : ℝ) < 1 := by rw [hq]; exact (div_lt_self (by norm_num) hB')
  have hn : (q^s)⁻¹ ≠ 0 := by unfold q; positivity
  obtain ⟨c,P,hP,hsum⟩ := falling_transfer hp s hz hz'
  refine ⟨c*(q^s)⁻¹,C ((q^s)⁻¹)*P, by rwa [natDegree_C_mul hn], ?_⟩
  rw [← hq, iteratedDeriv_fallingMoment (J_le p) s hz hz']
  have hh := (hsum.mul_left ((q : ℝ)^s)⁻¹).tsum_eq
  simp only [eval_mul,eval_C,Rat.cast_mul,Rat.cast_inv,Rat.cast_pow,mul_assoc]
  rw [hh]
  ring

end Jose
