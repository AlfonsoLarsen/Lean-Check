module

public import F.Violation

/-! From a bound on fixed supports with coefficients in a number field to
the usual fixed-degree measure for integer polynomials. -/

@[expose] public section
namespace Fred
open Height NumberField MvPolynomial

private theorem integer_height_bound (E : Subfield ℂ) [NumberField E]
    (a : ℤ) (H : ℕ) (ha : a.natAbs ≤ H) :
    logHeight₁ (a : E) ≤ (totalWeight E : ℝ) * Real.log (1 + (H:ℝ)) := by
  have hn (v : FinitePlace E) : Real.posLog (v (a:E)) = 0 := by
    rw [Real.posLog_eq_zero_iff]
    change |v.val (a:E)| ≤ 1
    rw [abs_of_nonneg (v.val.nonneg _)]
    have hna : IsNonarchimedean v.val := v.add_le
    exact hna.apply_intCast_le_one (map_zero_le v.val 1) (map_one v.val) (map_neg_eq_map v.val)
  rw [NumberField.logHeight₁_eq, finsum_eq_zero_of_forall_eq_zero hn, add_zero,
    totalWeight_eq_sum_mult, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro v _
  rw [v.map_intCast, Int.norm_eq_abs]
  have he : |(a:ℝ)| = (a.natAbs:ℝ) := by rw [Nat.cast_natAbs,Int.cast_abs]
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (Real.posLog_le_log_one_add (Nat.cast_nonneg _)).trans
    (Real.log_le_log (by positivity) ?_)
  gcongr

private theorem box {ι : Type} [Fintype ι] (D : ℕ) :
    ∃ s : Finset (ι →₀ ℕ), ∀ P : MvPolynomial ι ℤ, P.totalDegree ≤ D → P.support ⊆ s := by
  classical
  let pack (f : ι → Fin (D+1)) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (f i).val)
  refine ⟨Finset.univ.image pack, ?_⟩
  intro P hp m hm
  have hb (i : ι) : m i ≤ D := (le_degreeOf_of_mem_support i hm).trans
    ((degreeOf_le_totalDegree P i).trans hp)
  refine Finset.mem_image.mpr ⟨fun i => ⟨m i, Nat.lt_succ_of_le (hb i)⟩, Finset.mem_univ _, ?_⟩
  exact Finsupp.equivFunOnFinite.symm_apply_apply m

/-- A positive lower bound, uniform over all nonzero integer polynomials
of bounded degree, measured with their maximum absolute coefficient. -/
theorem fixed_degree (E : Subfield ℂ) [NumberField E] {ι : Type} [Fintype ι]
    (v : ι → ℂ) (h : ∀ s : Finset (ι →₀ ℕ), measure E s v) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : MvPolynomial ι ℤ, P ≠ 0 → P.totalDegree ≤ D →
      Real.exp (-(C * (1 + Real.log
        (1 + ((P.support.sup fun m => (P.coeff m).natAbs : ℕ) : ℝ))))) ≤ ‖MvPolynomial.aeval v P‖ := by
  classical
  obtain ⟨s,hs⟩ := box (ι := ι) D
  obtain ⟨C,hC,hv⟩ := h s
  refine ⟨C * (1 + s.card * (totalWeight E:ℝ)), by positivity, ?_⟩
  intro P hP hD
  let H := P.support.sup fun m => (P.coeff m).natAbs
  let a := fun m => ((P.coeff m):E)
  have hsup := hs P hD
  have ha (m : ι →₀ ℕ) : (P.coeff m).natAbs ≤ H := by
    by_cases hm : m ∈ P.support
    · exact Finset.le_sup (f := fun m => (P.coeff m).natAbs) hm
    · simp [notMem_support_iff.mp hm]
  have hmass : mass s a ≤ (1 + s.card * (totalWeight E:ℝ)) * (1 + Real.log (1 + (H:ℝ))) := by
    have hsum := Finset.sum_le_card_nsmul s (fun m => logHeight₁ (a m))
      ((totalWeight E:ℝ) * Real.log (1 + (H:ℝ))) (fun m _ => integer_height_bound E _ _ (ha m))
    rw [nsmul_eq_mul] at hsum
    unfold mass
    have hl : 0 ≤ Real.log (1 + (H:ℝ)) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    linarith only [hsum,hl,show 0 ≤ (s.card:ℝ) * (totalWeight E:ℝ) by positivity]
  obtain ⟨m,hm⟩ := support_nonempty.mpr hP
  have hne : a m ≠ 0 := Int.cast_ne_zero.mpr (mem_support_iff.mp hm)
  have he := hv a ⟨m,hsup hm,hne⟩
  have heq : ∑ m ∈ s, (a m : ℂ) * ∏ i, v i ^ m i = aeval v P := by
    rw [← Finset.sum_subset hsup (by
      intro m _ hm
      simp [a, notMem_support_iff.mp hm]), aeval_def, eval₂_eq]
    apply Finset.sum_congr rfl
    intro m _
    change E.subtype ((P.coeff m):E) * _ = _
    rw [map_intCast,eq_intCast]
    exact congrArg ((P.coeff m:ℂ) * ·)
      (Finsupp.prod_fintype m (fun i e => v i ^ e) (fun _ => pow_zero _)).symm
  rw [heq] at he
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) he
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hmass hC.le

#print axioms fixed_degree

end Fred
