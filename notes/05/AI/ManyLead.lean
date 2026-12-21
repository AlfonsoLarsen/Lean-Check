module
public import AI.MomentLead

/-! Normalizing by the largest moment reduces the directional derivative
to its unique highest-weight component at the limiting point. -/

@[expose] public section
open Filter Topology MvPolynomial Seam
namespace SeamAI
noncomputable section

variable {U : Ultrafilter ℕ} {E : Subfield ℂ} [NumberField E] {u : ℕ → ℕ}
    {r : ℝ} {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] {s : ι → ℕ}

omit [NumberField E] in
private lemma many_ratio_zero (g : Frame U u) {a b : ℕ} (hab : a < b) (j : ℕ) :
    Tendsto (fun k => ((((u (k+j):E)^(b-a))⁻¹ : E):ℂ)) atTop (𝓝 0) := by
  have hu : Tendsto (fun k => (u (k+j):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (g.mono.tendsto_atTop.comp (tendsto_add_atTop_nat j))
  have ht := (tendsto_inv_atTop_zero.comp hu).pow (b-a)
  rw [zero_pow (by omega : b-a ≠ 0)] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  change Tendsto (fun k => ‖E.subtype (((u (k+j):E)^(b-a))⁻¹)‖) atTop (𝓝 0)
  simpa only [map_inv₀, map_pow, map_natCast, norm_inv, norm_pow, Complex.norm_natCast,
    Function.comp_apply, inv_pow] using ht

theorem many_lead [CharZero (H U E)] (g : Frame U u)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r))
    (hsinj : Function.Injective s) (j : ℕ) {z : ι → ℕ → E} {v : ι → ℂ}
    (hz : ∀ i, Tendsto (fun k => (z i k : ℂ)) atTop (𝓝 (v i)))
    (F : MvPolynomial ι ℚ) (hF : ∀ i, aeval v (pderiv i F) ≠ 0) :
    (∑ i, momentCoeff U E u (s i) (s i) j 0 *
      aeval (fun l => Seam.mk U (z l)) (pderiv i F)) ≠ 0 ∧
    (∑ i, momentCoeff U E u (s i) (s i) j 0 *
      aeval (fun l => Seam.mk U (z l)) (pderiv i F))⁻¹ ∈ S g E := by
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  let w := fun i k => ((u (k+j) : E)^(s m-s i))⁻¹
  let d := fun (i : ι) k => aeval (fun l => z l k) (pderiv i F)
  have hw (i : ι) : Tendsto (fun k => (w i k:ℂ)) atTop (𝓝 (if m = i then 1 else 0)) := by
    by_cases him : m = i
    · subst i
      simpa only [w, tsub_self, pow_zero, inv_one, Subfield.coe_one, ite_true] using
        (tendsto_const_nhds (x := (1:ℂ)) (f := atTop (α:=ℕ)))
    · rw [ite_eq_right him]
      exact many_ratio_zero g ((hm i (Finset.mem_univ _)).lt_of_ne (hsinj.ne (Ne.symm him))) j
  have hlim : Tendsto (fun k => ((∑ i, w i k * d i k : E) : ℂ)) atTop
      (𝓝 (aeval v (pderiv m F))) := by
    change Tendsto (fun k => E.subtype (∑ i, w i k * d i k)) atTop _
    simp only [map_sum, map_mul, Subfield.subtype_apply]
    have h := tendsto_finsetSum (f := fun i k => (w i k:ℂ) * (d i k:ℂ))
      (a := fun i => (if m = i then 1 else 0) * aeval v (pderiv i F))
      Finset.univ (fun i _ => (hw i).mul (aeval_tendsto_rat hz (pderiv i F)))
    simpa only [ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq] using h
  obtain ⟨_,hi,hn⟩ := Star.unit_lim g hlim (hF m)
  have he (i : ι) : momentCoeff U E u (s i) (s i) j 0 =
      momentCoeff U E u (s m) (s m) j 0 * Seam.mk U (w i) := by
    unfold momentCoeff
    rw [← map_mul]
    apply congrArg (Seam.mk U)
    funext k
    change (u (k+j) : E)^(s i) = (u (k+j) : E)^(s m) * ((u (k+j) : E)^(s m-s i))⁻¹
    have hn' : (u (k+j):E) ≠ 0 := Nat.cast_ne_zero.mpr (g.pos _).ne'
    rw [pow_sub₀ _ hn' (hm i (Finset.mem_univ _)), mul_inv_rev, inv_inv,
      mul_comm _ ((u (k+j):E)^(s m))⁻¹, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hn'), one_mul]
  have step : (∑ i, momentCoeff U E u (s i) (s i) j 0 *
      aeval (fun l => Seam.mk U (z l)) (pderiv i F)) =
      momentCoeff U E u (s m) (s m) j 0 * Seam.mk U (fun k => ∑ i, w i k * d i k) := by
    have ea : (fun k => ∑ i, w i k * d i k) = ∑ i, w i * d i := by
      ext k
      rw [Finset.sum_apply]
      rfl
    rw [ea, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he i, mk_aeval_rat, map_mul, mul_assoc]
  rw [step]
  refine ⟨mul_ne_zero (momentCoeff_ne g _ _ _ _) hn, ?_⟩
  rw [mul_inv_rev]
  exact (S g E).mul_mem hi (R_le_S g (inv_R g (momentCoeff_mem g hl _ _ _ _)))

end
end SeamAI
