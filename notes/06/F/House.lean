module

public import Mathlib

/-!
# Comparing the two heights in the Fredholm series criterion

Nishioka's coefficient size is the maximum of the least positive
integer denominator and the largest modulus of a complex conjugate.
The relative logarithmic height used for compression is between the
logarithm of this size and twice the field degree times that logarithm.
-/

@[expose] public section
namespace Fred
open NumberField Height Filter Topology
noncomputable section

variable {E : Subfield ℂ} [NumberField E]

/-- The maximum of the least integer denominator and the house. -/
def size (x : E) : ℝ :=
  max (Algebra.natDenominator x : ℝ)
    (Finset.univ.sup' Finset.univ_nonempty (fun v : InfinitePlace E => v x))

private theorem den_pos (x : E) : 0 < Algebra.natDenominator x := by
  have hx : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr (.of_finite ℚ x)
  exact Nat.pos_of_ne_zero hx.natDenominator_ne_zero

lemma one_le_size (x : E) : 1 ≤ size x := by
  apply le_trans _ (le_max_left ..)
  exact_mod_cast den_pos x

/-- Taking the maximum over infinite places or over embeddings is equivalent. -/
lemma size_le_iff (x : E) (t : ℝ) : size x ≤ t ↔
    (Algebra.natDenominator x : ℝ) ≤ t ∧ ∀ σ : E →+* ℂ, ‖σ x‖ ≤ t := by
  simp only [size, max_le_iff, Finset.sup'_le_iff, Finset.mem_univ, forall_const,
    InfinitePlace.le_iff_le]

private lemma finite_bound (f : FinitePlace E → ℝ) (h : ∀ v, 0 ≤ f v ∧ f v ≤ 1) :
    ∏ᶠ v, f v ≤ 1 := by
  refine (finprod_induction (f := f) (fun a : ℝ => 0 ≤ a ∧ a ≤ 1)
    ⟨zero_le_one,le_rfl⟩ ?_ h).2
  intro a b ha hb
  exact ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

omit [NumberField E] in
private lemma sup_nonneg (v : AbsoluteValue E ℝ) (y : Fin 2 → E) :
    0 ≤ ⨆ i, v (y i) :=
  (v.nonneg (y 0)).trans (le_ciSup (Set.finite_range (fun i => v (y i))).bddAbove (0 : Fin 2))

/-- Any positive common denominator works, including the least one. -/
theorem height_bound {x : E} {D : ℕ} (hd : 0 < D)
    (hi : IsIntegral ℤ ((D:E) * x)) {h : ℝ} (hD : Real.log D ≤ h)
    (hh : ∀ σ : E →+* ℂ, ‖σ x‖ ≤ Real.exp h) :
    logHeight₁ x ≤ (2 * (totalWeight E:ℝ)) * h := by
  let y : Fin 2 → E := ![(D:E) * x, (D:E)]
  have hD' : (D:ℝ) ≤ Real.exp h := (Real.log_le_iff_le_exp (by positivity)).mp hD
  have hD0 : (D:E) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hy : y ≠ 0 := fun e => hD0 (congrFun e 1)
  have he : mulHeight₁ x = mulHeight y := by
    rw [← mul_div_cancel_left₀ x hD0, mulHeight₁_div_eq_mulHeight]
  have hfin : (∏ᶠ v : FinitePlace E, ⨆ i, v (y i)) ≤ 1 := by
    apply finite_bound
    intro v
    refine ⟨sup_nonneg v.val y, ciSup_le ?_⟩
    intro i
    have hna : IsNonarchimedean v.val := v.add_le
    apply hna.apply_le_one_of_isIntegral (R := ℤ)
      (fun _ => by simpa using hna.apply_intCast_le_one (map_zero_le v.val 1) (map_one v.val) v.val.map_neg)
    fin_cases i
    · exact hi
    · change IsIntegral ℤ (D:E)
      exact isIntegral_natCast D
  have hinf (v : InfinitePlace E) : (⨆ i, v (y i)) ≤ Real.exp (2*h) := by
    rw [two_mul,Real.exp_add]
    apply ciSup_le
    intro i
    fin_cases i
    · change v ((D:E) * x) ≤ _
      rw [map_mul, v.map_natCast]
      exact mul_le_mul hD' ((InfinitePlace.le_iff_le x _).mpr hh v) (v.val.nonneg _) (Real.exp_pos _).le
    · change v (D:E) ≤ _
      rw [v.map_natCast]
      apply hD'.trans
      exact le_mul_of_one_le_right (Real.exp_pos _).le
        ((show (1:ℝ) ≤ D by exact_mod_cast hd).trans hD')
  rw [logHeight₁_eq_log_mulHeight₁, Real.log_le_iff_le_exp (mulHeight₁_pos _),he,
    NumberField.mulHeight_eq hy]
  have hp := Finset.prod_nonneg (s := Finset.univ) (fun (v : InfinitePlace E) _ =>
    pow_nonneg (sup_nonneg v.val y) v.mult)
  apply le_trans (mul_le_of_le_one_right hp hfin)
  rw [show 2 * (totalWeight E:ℝ) * h = (totalWeight E:ℝ) * (2*h) by ring,
    Real.exp_natCast_mul, totalWeight_eq_sum_mult, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀
  · exact fun v _ => pow_nonneg (sup_nonneg v.val y) _
  · exact fun v _ => pow_le_pow_left₀ (sup_nonneg v.val y) (hinf v) _

theorem height_size (x : E) :
    logHeight₁ x ≤ (2 * (totalWeight E:ℝ)) * Real.log (size x) := by
  obtain ⟨hd,hh⟩ := (size_le_iff x (size x)).mp le_rfl
  have hi := Algebra.isIntegral_natDenominator_smul x
  rw [nsmul_eq_mul] at hi
  refine height_bound (den_pos x) hi (Real.log_le_log (Nat.cast_pos.mpr (den_pos x)) hd) ?_
  rwa [Real.exp_log (zero_lt_one.trans_le (one_le_size x))]

theorem log_size_le_height (x : E) : Real.log (size x) ≤ logHeight₁ x := by
  rw [logHeight₁_eq_log_mulHeight₁]
  refine Real.log_le_log (zero_lt_one.trans_le (one_le_size x)) ?_
  refine (size_le_iff _ _).mpr ⟨natDenominator_le_mulHeight₁ x,?_⟩
  rw [← InfinitePlace.le_iff_le]
  intro v
  rw [NumberField.mulHeight₁_eq]
  have h (w : InfinitePlace E) : 1 ≤ max (w x) 1 ^ w.mult :=
    one_le_pow₀ (le_max_right ..)
  refine (le_max_left (v x) 1).trans ?_
  refine (le_self_pow₀ (le_max_right ..) v.mult_ne_zero).trans ?_
  have hh := Finset.le_prod_max_one (Finset.mem_univ v)
    (fun w : InfinitePlace E => max (w x) 1 ^ w.mult)
  simp only [max_eq_left (h _)] at hh
  exact hh.trans (le_mul_of_one_le_right (zero_le_one.trans (Finset.one_le_prod₀ fun w _ => h w))
    (one_le_finprod fun _ => le_max_right ..))

theorem height_limit {c : ℕ → E} {d : ℕ} {h : ℕ → ℝ} (hd : 2 ≤ d)
    (hh : ∀ k, ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D:E) * c k) ∧ Real.log D ≤ h k ∧
      ∀ σ : E →+* ℂ, ‖σ (c k)‖ ≤ Real.exp (h k))
    (hl : Tendsto (fun k => h k / (d:ℝ)^k) atTop (𝓝 0)) :
    Tendsto (fun k => logHeight₁ (c k) / (d:ℝ)^k) atTop (𝓝 0) := by
  have ht := hl.const_mul (2 * (totalWeight E:ℝ))
  rw [mul_zero] at ht
  refine squeeze_zero (fun k => div_nonneg (zero_le_logHeight₁ _) (by positivity)) ?_ ht
  intro k
  obtain ⟨D,hD,hI,hd',hv⟩ := hh k
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (height_bound hD hI hd' hv) (by positivity)

theorem size_limit {c : ℕ → E} {d : ℕ} (hd : 2 ≤ d)
    (hl : Tendsto (fun k => Real.log (size (c k)) / (d:ℝ)^k) atTop (𝓝 0)) :
    Tendsto (fun k => logHeight₁ (c k) / (d:ℝ)^k) atTop (𝓝 0) := by
  have ht := hl.const_mul (2 * (totalWeight E:ℝ))
  rw [mul_zero] at ht
  refine squeeze_zero (fun k => div_nonneg (zero_le_logHeight₁ _) (by positivity)) ?_ ht
  intro k
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (height_size _) (by positivity)

/-- The two coefficient hypotheses are equivalent in a fixed number field. -/
theorem size_limit_iff {c : ℕ → E} {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun k => Real.log (size (c k)) / (d:ℝ)^k) atTop (𝓝 0) ↔
    Tendsto (fun k => logHeight₁ (c k) / (d:ℝ)^k) atTop (𝓝 0) := by
  refine ⟨size_limit hd, fun ht => ?_⟩
  exact squeeze_zero (fun k => div_nonneg (Real.log_nonneg (one_le_size _)) (by positivity))
    (fun k => div_le_div_of_nonneg_right (log_size_le_height _) (by positivity)) ht

#print axioms size_limit_iff
#print axioms height_limit
#print axioms log_size_le_height
#print axioms size_limit

end
end Fred
