module

public import F.Cyclo

/-! A fixed bound on the absolute values of all conjugates cannot replace
a fixed field. Evaluating the integral minimal polynomial at 1 proves
that the degrees of the constructed coefficients tend to infinity. -/

@[expose] public section
open Polynomial Filter Topology
namespace Fred
noncomputable section

private theorem residual_product (s : Multiset ℂ) (hs : ∀ z ∈ s, ‖z‖ ≤ 4) :
    ‖(s.map (fun z : ℂ => 1 - z)).prod‖ ≤ 5 ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h₁ : ‖1 - a‖ ≤ 5 :=
      (norm_sub_le (1:ℂ) a).trans (by rw [norm_one]; linarith [hs a (Multiset.mem_cons_self _ _)])
    have h₂ := ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ']
    exact mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)

theorem cyclo_gap {z : ℂ} (hz : z ≠ 1) (hi : IsIntegral ℤ z)
    (hb : ∀ y : ℂ, IsConjRoot ℚ z y → ‖y‖ ≤ 4) :
    1 ≤ ‖1-z‖ * (5:ℝ) ^ (minpoly ℚ z).natDegree := by
  classical
  have hi' : IsIntegral ℚ z := hi.tower_top
  let p := minpoly ℚ z
  have hn : aeval (1:ℂ) p ≠ 0 := by
    intro h
    have he : IsConjRoot ℚ z (1:ℂ) := (isConjRoot_iff_aeval_eq_zero hi').mpr h
    have hz' := minpoly.aeval ℚ z
    rw [isConjRoot_def] at he
    rw [he,minpoly.one,map_sub,aeval_X,map_one,sub_eq_zero] at hz'
    exact hz hz'
  let a : ℤ := aeval (1:ℤ) (minpoly ℤ z)
  have heval : aeval (1:ℂ) p = (a:ℂ) := by
    unfold p a
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi, aeval_map_algebraMap]
    simpa using aeval_algebraMap_apply ℂ (1:ℤ) (minpoly ℤ z)
  have hne : a ≠ 0 := by
    intro h
    exact hn (by rw [heval,h,Int.cast_zero])
  have hlow : 1 ≤ ‖aeval (1:ℂ) p‖ := by
    rw [heval,Complex.norm_intCast,← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  have hsplit := IsAlgClosed.splits (p.map (algebraMap ℚ ℂ))
  have hmem : z ∈ p.aroots ℂ := mem_aroots.mpr ⟨minpoly.ne_zero hi', minpoly.aeval ℚ z⟩
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hmem
  have hcard : s.card ≤ p.natDegree := by
    have h := hsplit.natDegree_eq_card_roots
    rw [Polynomial.natDegree_map] at h
    change p.natDegree = (p.aroots ℂ).card at h
    rw [hs,Multiset.card_cons] at h
    omega
  have hbound := residual_product s (fun y hy =>
    hb y ((isConjRoot_iff_aeval_eq_zero hi').mpr
      (mem_aroots.mp (show y ∈ p.aroots ℂ by rw [hs]; exact Multiset.mem_cons_of_mem hy)).2))
  rw [hsplit.aeval_eq_prod_aroots_of_monic (minpoly.monic hi'), hs, Multiset.map_cons,
      Multiset.prod_cons,norm_mul] at hlow
  exact hlow.trans (mul_le_mul_of_nonneg_left
    (hbound.trans (pow_le_pow_right₀ (by norm_num) hcard)) (norm_nonneg _))

theorem cyclo_degrees {c : ℕ → ℝ} (hl : Tendsto c atTop (𝓝 1))
    (hu : ∀ n, c n < 1) (h : ∀ n, Cyclo (c n)) :
    Tendsto (fun n => (minpoly ℚ (c n:ℂ)).natDegree) atTop atTop := by
  refine tendsto_atTop.mpr fun N => ?_
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub hl).mul_const ((5:ℝ)^N)
  rw [sub_self,zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have hne : (c n:ℂ) ≠ 1 := by exact_mod_cast (hu n).ne
  have hgap := cyclo_gap hne (h n).bounded.1 (h n).bounded.2
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (hu n).le)] at hgap
  by_contra! hsmall
  exact (not_lt_of_ge (hgap.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) hsmall.le) (sub_nonneg.mpr (hu n).le)))) hn

theorem cyclo_no_fixed_field {c : ℕ → ℝ} (hl : Tendsto c atTop (𝓝 1))
    (hu : ∀ n, c n < 1) (h : ∀ n, Cyclo (c n))
    (E : Subfield ℂ) [NumberField E] :
    ∀ᶠ n in atTop, (c n:ℂ) ∉ E := by
  filter_upwards [(cyclo_degrees hl hu h).eventually
    (eventually_gt_atTop (Module.finrank ℚ E))] with n hn
  intro he
  let x : E := ⟨c n,he⟩
  let φ := E.subtype.toRatAlgHom
  have heq : minpoly ℚ (c n:ℂ) = minpoly ℚ x := minpoly.algHom_eq φ φ.injective x
  have hle : (minpoly ℚ x).natDegree ≤ Module.finrank ℚ E := minpoly.natDegree_le x
  rw [← heq] at hle
  exact not_lt_of_ge hle hn

/-- An exact algebraic Fredholm value with nonzero algebraic-integer coefficients
of uniformly bounded house, escaping every fixed number field. -/
theorem unbounded_counterexample :
    ∃ c : ℕ → ℝ, StrictMono c ∧ Tendsto c atTop (𝓝 1) ∧
      (∀ n, 0 < c n ∧ c n < 1 ∧ Cyclo (c n) ∧ IsIntegral ℤ (c n:ℂ) ∧
        ∀ y : ℂ, IsConjRoot ℚ (c n:ℂ) y → ‖y‖ ≤ 4) ∧
      Tendsto (fun n => (minpoly ℚ (c n:ℂ)).natDegree) atTop atTop ∧
      (∀ E : Subfield ℂ, ∀ [NumberField E], ∀ᶠ n in atTop, (c n:ℂ) ∉ E) ∧
      HasSum (fun n => c n * (1/2:ℝ)^(2^n)) (1/2) := by
  obtain ⟨c,hm,hl,hc,hs⟩ := cyclo_counterexample
  have hu (n) := (hc n).2.1
  have h (n) := (hc n).2.2.1
  exact ⟨c,hm,hl,hc,cyclo_degrees hl hu h,fun E _ => cyclo_no_fixed_field hl hu h E,hs⟩

end
end Fred
