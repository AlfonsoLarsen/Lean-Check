module
public import Jose.BoundDef

@[expose] public section

/-!
# Algebraic independence with one additional Liouville number

This extends the fixed-pair argument from Digital Seams to arbitrary families.
Clearing denominators and the local estimates are adapted from the corresponding
lemmas of the previous note. Regrouping now uses the option-variable equivalence.
-/

open Finset Filter Topology
noncomputable section
namespace Jose
variable {σ : Type}

private theorem intToRat {ι : Type} {x : ι → ℝ}
    (h : ∀ P : MvPolynomial ι ℤ, MvPolynomial.aeval x P = 0 → P = 0) :
    AlgebraicIndependent ℚ x := by
  have : Algebra.IsAlgebraic ℤ ℚ :=
    ⟨fun z => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℚ).mpr (.of_finite ℚ z)⟩
  apply AlgebraicIndependent.extendScalars (R := ℤ)
  exact algebraicIndependent_iff.mpr h

/-- No uniformity across polynomial supports is necessary. -/
theorem indep_of_bound (x : σ → ℝ) (h : Bound x) : AlgebraicIndependent ℚ x := by
  classical
  apply intToRat
  intro P hP
  by_contra hne
  obtain ⟨K,hK⟩ := h P.support
  obtain ⟨H,hH⟩ := pow_unbounded_of_one_lt
    (∑ t ∈ P.support, |(P.coeff t : ℝ)|) (by norm_num : 1 < (2:ℝ))
  have hb (t : σ →₀ ℕ) : |(P.coeff t : ℝ)| ≤ (2 : ℝ)^H := by
    by_cases ht : t ∈ P.support
    · exact (single_le_sum (f := fun v => |(P.coeff v : ℝ)|)
        (fun _ _ => abs_nonneg _) ht).trans hH.le
    · have he : P.coeff t = 0 := by simpa [MvPolynomial.mem_support_iff] using ht
      simp [he]
  have hpos := hK H P (by rfl) hb hne
  rw [hP,abs_zero] at hpos
  exact (not_le.mpr (by positivity)) hpos

private theorem coeffForm (x : σ → ℝ) (h : Bound x) (F : Finset (σ →₀ ℕ)) :
    ∃ K : ℕ, ∀ H : ℕ, ∀ p : (σ →₀ ℕ) → ℤ,
      (∀ t ∈ F, (p t).natAbs ≤ 2^H) → (∃ t ∈ F, p t ≠ 0) →
      1 / (2:ℝ) ^ (K * (H+1)) ≤
        |∑ t ∈ F, (p t : ℝ) * t.prod (fun i k => x i ^ k)| := by
  classical
  obtain ⟨K,hK⟩ := h F
  refine ⟨K, ?_⟩
  intro H p hp hne
  let P : MvPolynomial σ ℤ := ∑ t ∈ F, MvPolynomial.monomial t (p t)
  have hc (t : σ →₀ ℕ) : P.coeff t = if t ∈ F then p t else 0 := by
    simp [P,MvPolynomial.coeff_monomial]
  have hs : P.support ⊆ F := by
    intro t ht
    by_contra hn
    exact MvPolynomial.mem_support_iff.mp ht (by simp [hc,hn])
  have hb (t : σ →₀ ℕ) : |(P.coeff t : ℝ)| ≤ (2 : ℝ)^H := by
    rw [hc]
    split
    · next ht =>
      have hreal := Nat.cast_le (α := ℝ) |>.mpr (hp t ht)
      simpa [Nat.cast_natAbs] using hreal
    · simp only [Int.cast_zero, abs_zero]
      positivity
  obtain ⟨t,ht,ht'⟩ := hne
  have hz : P ≠ 0 := by
    intro hz
    have he := hc t
    simp [hz,ht] at he
    exact ht' he.symm
  have hlow := hK H P hs hb hz
  simpa only [P, map_sum, MvPolynomial.aeval_monomial, algebraMap_int_eq, Int.coe_castRingHom] using hlow

open Polynomial

/-- One common power of the denominator clears the whole finite family.
The bound and the construction also work for the zero polynomial. -/
private theorem clear_poly (s : Finset (σ →₀ ℕ)) (p : (σ →₀ ℕ) → Polynomial ℤ) :
    ∃ d : ℕ, ∀ (a : ℤ) (b : ℕ), 0 < b → ∃ P : (σ →₀ ℕ) → ℤ, ∀ r ∈ s,
      (P r : ℝ) = (b : ℝ)^d * ((Polynomial.aeval ((a:ℝ) / b)) (p r) : ℝ) := by
  let d := s.sup (fun r => (p r).natDegree)
  refine ⟨d, ?_⟩
  intro a b hb
  refine ⟨fun r => ∑ i ∈ range ((p r).natDegree + 1),
    (p r).coeff i * a^i * (b:ℤ)^(d-i), ?_⟩
  intro r hr
  have hd : (p r).natDegree ≤ d := Finset.le_sup (f := fun r => (p r).natDegree) hr
  rw [Int.cast_sum, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hid : i ≤ d := (Nat.le_of_lt_succ (mem_range.mp hi)).trans hd
  rw [zsmul_eq_mul, div_pow, div_eq_mul_inv]
  push_cast
  rw [pow_sub₀ (b:ℝ) (by positivity) hid]
  ring

private theorem local_lip (x : σ → ℝ) (z : ℝ) (s : Finset (σ →₀ ℕ)) (p : (σ →₀ ℕ) → Polynomial ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t-z| < ε →
      |(∑ r ∈ s, ((Polynomial.aeval t) (p r) : ℝ) * (r.prod (fun i k => x i ^ k))) -
        (∑ r ∈ s, ((Polynomial.aeval z) (p r) : ℝ) * (r.prod (fun i k => x i ^ k)))| ≤ C * |t-z| := by
  let F := fun t : ℝ => ∑ r ∈ s, ((Polynomial.aeval t) (p r) : ℝ) * (r.prod (fun i k => x i ^ k))
  have hd : DifferentiableAt ℝ F z := by
    exact DifferentiableAt.fun_sum (A := fun r : (σ →₀ ℕ) => fun t : ℝ =>
      ((Polynomial.aeval t) (p r) : ℝ) * (r.prod (fun i k => x i ^ k)))
      (fun r _ => (p r).differentiableAt_aeval.mul_const _)
  obtain ⟨C,hC⟩ := hd.isBigO_sub.bound
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp hC
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ε, hε, ?_⟩
  intro t ht
  have hb := h (y := t) (by rwa [Real.dist_eq])
  simp only [Real.norm_eq_abs] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (abs_nonneg _))

private theorem choose_height (K d b : ℕ) (hb : 2 ≤ b) :
    ∃ H : ℕ, b^(d+1) ≤ 2^H ∧ (2:ℝ)^(K*(H+1)) ≤ (b:ℝ)^((d+3)*K) := by
  let H := Nat.log 2 (b^(d+1)) + 1
  refine ⟨H, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le, ?_⟩
  have hb0 : 0 < b := by omega
  have h2 : 2^(H+1) ≤ b^(d+3) := by
    unfold H
    rw [pow_succ, pow_succ, show d+3 = (d+1)+2 by omega, pow_add b (d+1) 2, sq, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_log_le_self 2 (by positivity)) hb) hb
  rw [Nat.mul_comm K, pow_mul, pow_mul (b:ℝ)]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2) _

private theorem approximate_near (z : ℝ) (hz : Liouville z) (A : ℝ) (n : ℕ)
    (P : ℝ → Prop) (hP : ∀ᶠ t in 𝓝 z, P t) :
    ∃ (a : ℤ) (b : ℕ), 2 ≤ b ∧ A ≤ (b:ℝ) ∧ P ((a:ℝ)/b) ∧
      |(a:ℝ)/b-z| < 1 / (b:ℝ)^(n+1) := by
  obtain ⟨ε, hε, hP'⟩ := Metric.eventually_nhds_iff.mp hP
  obtain ⟨N, hN⟩ := exists_nat_gt (max A (1/ε))
  obtain ⟨b, ⟨a, _, ha⟩, hb, hb'⟩ := ((hz.frequently_exists_num (n+1)).and_eventually
    ((eventually_ge_atTop 2).and (eventually_ge_atTop N))).exists
  have hb0 : 0 < b := by omega
  have hA := max_lt_iff.mp (hN.trans_le (Nat.cast_le.mpr hb' : (N:ℝ) ≤ b))
  rw [abs_sub_comm] at ha
  refine ⟨a, b, hb, hA.1.le, hP' ?_, ha⟩
  rw [Real.dist_eq]
  refine ha.trans (lt_of_le_of_lt ?_ ((one_div_lt (by positivity : 0 < (b:ℝ)) hε).mpr hA.2))
  apply one_div_le_one_div_of_le (by positivity)
  simpa only [pow_one] using pow_le_pow_right₀
    (by exact_mod_cast (show 1 ≤ b by omega) : 1 ≤ (b:ℝ)) (by omega : 1 ≤ n+1)

private theorem coeff_near (z : ℝ) (hz : Liouville z) (s : Finset (σ →₀ ℕ))
    (p : (σ →₀ ℕ) → Polynomial ℤ) (r₀ : (σ →₀ ℕ)) (hp : p r₀ ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in 𝓝 z, aeval t (p r₀) ≠ 0 ∧
      ∀ r ∈ s, |aeval t (p r)| ≤ A := by
  let f := fun r => |aeval z (p r)| + 1
  have hf (r : (σ →₀ ℕ)) (_ : r ∈ s) : 0 ≤ f r := by unfold f; positivity
  refine ⟨∑ r ∈ s, f r, sum_nonneg hf, ?_⟩
  have hn : aeval z (p r₀) ≠ 0 := fun he => hz.transcendental ⟨p r₀, hp, he⟩
  have hne : ∀ᶠ t in 𝓝 z, aeval t (p r₀) ≠ 0 :=
    ((p r₀).continuousAt_aeval (a := z)).tendsto.eventually_ne hn
  apply hne.and
  apply s.finite_toSet.eventually_all.mpr
  intro r hr
  have hlt : |aeval z (p r)| < f r := by unfold f; linarith
  have ht : ∀ᶠ t in 𝓝 z, |aeval t (p r)| < f r :=
    ((p r).continuousAt_aeval (a := z)).tendsto.abs.eventually_lt_const hlt
  exact ht.mono fun _ h => h.le.trans (single_le_sum hf hr)

private theorem budget (b : ℕ) (hb : 0 < b) (d k : ℕ) (C w e : ℝ) (hc : C ≤ b)
    (hwe : |w| ≤ C * |e|) (he : |e| < 1 / (b:ℝ)^(d+k+1)) :
    |(b:ℝ)^d * w| < 1 / (b:ℝ)^k := by
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (b:ℝ)^d)]
  calc
    _ ≤ (b:ℝ)^d * ((b:ℝ) * |e|) :=
      mul_le_mul_of_nonneg_left (hwe.trans
        (mul_le_mul_of_nonneg_right hc (abs_nonneg _))) (by positivity)
    _ < (b:ℝ)^d * ((b:ℝ) * (1 / (b:ℝ)^(d+k+1))) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left he (by positivity)) (by positivity)
    _ = 1 / (b:ℝ)^k := by rw [pow_succ, pow_add]; field_simp

/-- An integer polynomial, collected with respect to all but the last variable,
cannot vanish when the initial family has a fixed-support measure and z is Liouville. -/
private theorem liouville_poly (x : σ → ℝ) (z : ℝ) (h : Bound x) (hz : Liouville z)
    (s : Finset (σ →₀ ℕ)) (p : (σ →₀ ℕ) → Polynomial ℤ) (hp : ∃ r ∈ s, p r ≠ 0) :
    (∑ r ∈ s, ((Polynomial.aeval z) (p r) : ℝ) * (r.prod (fun i k => x i ^ k))) ≠ 0 := by
  intro hzero
  obtain ⟨r₀, hr₀, hp₀⟩ := hp
  obtain ⟨K, hK⟩ := coeffForm x h s
  obtain ⟨d, hd⟩ := clear_poly s p
  obtain ⟨C, _, ε, hε, hLip⟩ := local_lip x z s p
  obtain ⟨A, _, hA⟩ := coeff_near z hz s p r₀ hp₀
  have hnear : ∀ᶠ t in 𝓝 z, |t-z| < ε :=
    Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun _ ht => by rwa [Real.dist_eq] at ht⟩
  obtain ⟨a, b, hb, hbig, ⟨hclose, hn, hbound⟩, he⟩ :=
    approximate_near z hz (max C A) (d + (d+3)*K) _ (hnear.and hA)
  have hb0 : 0 < b := by omega
  have hC := (max_le_iff.mp hbig).1
  have hAb := (max_le_iff.mp hbig).2
  obtain ⟨P, hP⟩ := hd a b hb0
  obtain ⟨H, hH, hcost⟩ := choose_height K d b hb
  have hsize (r : (σ →₀ ℕ)) (hr : r ∈ s) : (P r).natAbs ≤ 2^H := by
    refine le_trans ?_ hH
    have hcast : ((P r).natAbs : ℝ) ≤ (b:ℝ)^(d+1) := by
      rw [Nat.cast_natAbs, Int.cast_abs, hP r hr, abs_mul,
        abs_of_pos (by positivity : (0:ℝ) < (b:ℝ)^d), pow_succ]
      exact mul_le_mul_of_nonneg_left ((hbound r hr).trans hAb) (by positivity)
    exact_mod_cast hcast
  have hnonzero : P r₀ ≠ 0 := by
    have hpr : (P r₀ : ℝ) ≠ 0 := by
      rw [hP r₀ hr₀]
      exact mul_ne_zero (by positivity) hn
    exact_mod_cast hpr
  have hlower := hK H P hsize ⟨r₀, hr₀, hnonzero⟩
  have hmul : (∑ r ∈ s, (P r : ℝ) * (r.prod (fun i k => x i ^ k))) =
      (b:ℝ)^d * ∑ r ∈ s, aeval ((a:ℝ)/b) (p r) * (r.prod (fun i k => x i ^ k)) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun r hr => by rw [hP r hr, mul_assoc]
  rw [hmul] at hlower
  have hsmall := hLip ((a:ℝ)/b) hclose
  rw [hzero, sub_zero] at hsmall
  exact (not_lt_of_ge ((one_div_le_one_div_of_le (by positivity) hcost).trans hlower))
    (budget b hb0 d ((d+3)*K) C _ _ hC hsmall he)

private def evalGrouped (x : σ → ℝ) (y : ℝ) :
    MvPolynomial σ (Polynomial ℤ) →+* ℝ :=
  MvPolynomial.eval₂Hom (Polynomial.aeval y).toRingHom x

private theorem regroup_eval (x : σ → ℝ) (y : ℝ) :
    (evalGrouped x y).comp (MvPolynomial.optionEquivRight ℤ σ).toRingEquiv.toRingHom =
      (MvPolynomial.aeval (R := ℤ) (Option.elim · y x : Option σ → ℝ)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro n
    simp [evalGrouped]
  · intro i
    cases i <;> simp [evalGrouped]

private theorem grouped_sum (x : σ → ℝ) (y : ℝ) (Q : MvPolynomial σ (Polynomial ℤ)) :
    evalGrouped x y Q =
      ∑ r ∈ Q.support, Polynomial.aeval y (Q.coeff r) * r.prod (fun i k => x i ^ k) := by
  conv_lhs => rw [Q.as_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [evalGrouped, MvPolynomial.eval₂Hom_monomial]
  rfl

/-- The same fixed-support measure allows one extra real Liouville number. -/
theorem indep_liouville (x : σ → ℝ) (h : Bound x) (y : ℝ) (hy : Liouville y) :
    AlgebraicIndependent ℚ (Option.elim · y x : Option σ → ℝ) := by
  apply intToRat
  intro P hP
  by_contra hne
  let Q := MvPolynomial.optionEquivRight ℤ σ P
  have hQ : Q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.optionEquivRight ℤ σ).injective).mpr hne
  obtain ⟨r,hr⟩ := MvPolynomial.support_nonempty.mpr hQ
  apply liouville_poly x y h hy Q.support (fun t => Q.coeff t)
    ⟨r,hr,MvPolynomial.mem_support_iff.mp hr⟩
  rw [← grouped_sum]
  exact (DFunLike.congr_fun (regroup_eval x y) P).trans hP

end Jose
