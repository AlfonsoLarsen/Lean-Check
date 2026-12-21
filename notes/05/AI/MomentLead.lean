module
public import AI.MomentCoeff
public import AI.Limit

/-!
# Dominance of the higher moment in a polynomial differential

After dividing by the larger power of the shifted index, the coefficient
converges to the second derivative component. The removed power is a unit
of sublinear height.
-/

@[expose] public section
open Filter Topology MvPolynomial Seam
namespace SeamAI
noncomputable section

variable {U : Ultrafilter ℕ} {E : Subfield ℂ} [NumberField E] {u : ℕ → ℕ}
  {r : ℝ} {s t : ℕ}

omit [NumberField E] in
private lemma moment_ratio_zero (g : Frame U u) (hst : s < t) (j : ℕ) :
    Tendsto (fun k => ((((u (k+j):E)^(t-s))⁻¹ : E):ℂ)) atTop (𝓝 0) := by
  have hu : Tendsto (fun k => (u (k+j):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (g.mono.tendsto_atTop.comp (tendsto_add_atTop_nat j))
  have ht := (tendsto_inv_atTop_zero.comp hu).pow (t-s)
  rw [zero_pow (by omega : t-s ≠ 0)] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  change Tendsto (fun k => ‖E.subtype (((u (k+j):E)^(t-s))⁻¹)‖) atTop (𝓝 0)
  simpa only [map_inv₀, map_pow, map_natCast, norm_inv, norm_pow, Complex.norm_natCast,
    Function.comp_apply, inv_pow] using ht

theorem moment_lead [CharZero (H U E)] (g : Frame U u)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r))
    (hst : s < t) (j : ℕ) {z : Fin 2 → ℕ → E} {v : Fin 2 → ℂ}
    (hz : ∀ i, Tendsto (fun k => (z i k : ℂ)) atTop (𝓝 (v i)))
    (F : MvPolynomial (Fin 2) ℚ) (hF : aeval v (pderiv 1 F) ≠ 0) :
    momentCoeff U E u s t j 0 * aeval (fun i => Seam.mk U (z i)) (pderiv 0 F) +
      momentCoeff U E u s t j 1 * aeval (fun i => Seam.mk U (z i)) (pderiv 1 F) ≠ 0 ∧
    (momentCoeff U E u s t j 0 * aeval (fun i => Seam.mk U (z i)) (pderiv 0 F) +
      momentCoeff U E u s t j 1 * aeval (fun i => Seam.mk U (z i)) (pderiv 1 F))⁻¹ ∈ S g E := by
  let w := fun k => ((u (k+j) : E)^(t-s))⁻¹
  let d := fun (i : Fin 2) k => aeval (fun l => z l k) (pderiv i F)
  have hw : Tendsto (fun k => (w k:ℂ)) atTop (𝓝 0) := moment_ratio_zero g hst j
  have hlim : Tendsto (fun k => ((w k * d 0 k + d 1 k : E) : ℂ)) atTop
      (𝓝 (aeval v (pderiv 1 F))) := by
    simpa only [Subfield.coe_add, Subfield.coe_mul, zero_mul, zero_add, d] using
      (hw.mul (aeval_tendsto_rat hz (pderiv 0 F))).add (aeval_tendsto_rat hz (pderiv 1 F))
  obtain ⟨_,hi,hn⟩ := Star.unit_lim g hlim hF
  have he : momentCoeff U E u s t j 0 = momentCoeff U E u s t j 1 * Seam.mk U w := by
    unfold momentCoeff
    rw [← map_mul]
    apply congrArg (Seam.mk U)
    funext k
    change (u (k+j) : E)^s = (u (k+j) : E)^t * ((u (k+j) : E)^(t-s))⁻¹
    have hn' : (u (k+j):E) ≠ 0 := Nat.cast_ne_zero.mpr (g.pos _).ne'
    rw [pow_sub₀ _ hn' hst.le, mul_inv_rev, inv_inv, mul_comm _ ((u (k+j):E)^t)⁻¹,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hn'), one_mul]
  rw [mk_aeval_rat, mk_aeval_rat, he, mul_assoc, ← mul_add]
  refine ⟨mul_ne_zero (momentCoeff_ne g s t j 1) hn, ?_⟩
  rw [mul_inv_rev]
  exact (S g E).mul_mem hi (R_le_S g (inv_R g (momentCoeff_mem g hl s t j 1)))

end
end SeamAI
