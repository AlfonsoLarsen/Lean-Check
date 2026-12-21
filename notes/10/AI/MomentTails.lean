module

public import AI.MomentDefs

/-! Prefix heights and geometric errors for pairs of Lambert moments.
A strict gap in the desired exponent absorbs the polynomial factors. -/
@[expose] public section
open Height Filter Topology
namespace SeamAI
noncomputable section

variable {E : Subfield ℂ} [NumberField E] {a : E} {u : ℕ → ℕ}

theorem mom_light (hu : StrictMono u) (s : ℕ) :
    Light u (fun k => (u k : E)^s) := by
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using
    light_poly ((Polynomial.X : Polynomial E)^s) hu

theorem momPref_budget (a : E) (s : ℕ)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    {r : ℝ} (hr : 1 < r) (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (momPref a u s k) ≤ C * (u k : ℝ) := by
  simpa only [Seam.part, row, zero_sub, logHeight₁_neg, momPref] using
    (mom_light (E := E) hu s).budget (α := a) hu hp hr hl 0

theorem momZ_budget (a : E) (s t : ℕ)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    {r : ℝ} (hr : 1 < r) (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (momZ a u s t k 0) + logHeight₁ (momZ a u s t k 1) ≤
      C * (u k : ℝ) := by
  obtain ⟨A,hA,hs⟩ := momPref_budget a s hu hp hr hl
  obtain ⟨B,hB,ht⟩ := momPref_budget a t hu hp hr hl
  refine ⟨A+B,add_pos hA hB,fun k => ?_⟩
  rw [add_mul]
  exact add_le_add (hs k) (ht k)

omit [NumberField E] in
theorem momPref_coe (a : E) (u : ℕ → ℕ) (s k : ℕ) :
    (momPref a u s k : ℂ) =
      ∑ i ∈ Finset.range k, (u i : ℂ)^s * ((a : ℂ)^u i / (1-(a : ℂ)^u i)) := by
  change E.subtype (∑ i ∈ Finset.range k, (u i : E)^s * (a ^ u i / (1-a ^ u i))) = _
  simp only [map_sum, map_mul, map_div₀, map_sub, map_one, map_pow, map_natCast,
    Subfield.subtype_apply]

theorem momPref_limit (ha : a ≠ 0) (ha1 : ‖(a : ℂ)‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k) (s : ℕ) :
    Tendsto (fun k => (momPref a u s k : ℂ)) atTop (𝓝 (moment (a : ℂ) u s)) := by
  have h := (mom_light (E := E) hu s).summable hu hp ha ha1
  simp only [row,Subfield.coe_mul,Subfield.coe_div,Subfield.coe_sub,Subfield.coe_one,
    Seam.val_pow, show ∀ k : ℕ, ((k : E) : ℂ) = (k : ℂ) from fun k => map_natCast E.subtype k] at h
  exact h.hasSum.tendsto_sum_nat.congr fun k => (momPref_coe a u s k).symm

theorem momZ_limit (ha : a ≠ 0) (ha1 : ‖(a : ℂ)‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k) (s t : ℕ) (j : Fin 2) :
    Tendsto (fun k => (momZ a u s t k j : ℂ)) atTop
      (𝓝 (![moment (a : ℂ) u s, moment (a : ℂ) u t] j)) := by
  fin_cases j
  · exact momPref_limit ha ha1 hu hp s
  · exact momPref_limit ha ha1 hu hp t


theorem momPref_tail_shift (ha : a ≠ 0) (ha1 : ‖(a : ℂ)‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    {r : ℝ} (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r))
    {d J w : ℕ} (hd : 0 < d) (hw : (w : ℝ) / d < r ^ J) (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      ‖(momPref a u s (k+J) : ℂ) - moment (a : ℂ) u s‖ ≤
        C * ‖(a : ℂ)‖ ^ (u k / d * w) := by
  let l := Real.log ‖(a:ℂ)‖
  have hneg : l < 0 := Real.log_neg (Seam.norm_pos_alpha ha) ha1
  have hw0 : 0 ≤ (w : ℝ) / d := by positivity
  have hr0 := hw0.trans_lt hw
  have hl' : l < l * (w / (d : ℝ)) / r^J := by
    rw [lt_div_iff₀ hr0]
    exact mul_lt_mul_of_neg_left hw hneg
  obtain ⟨f,hf,hf'⟩ := exists_between hl'
  have hf0 : f < 0 := hf'.trans_le
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg.le hw0) hr0.le)
  obtain ⟨M,hM,hm⟩ := (mom_light (E := E) hu s).major hu hp ha ha1 hf
  simp only [row,Subfield.coe_mul,Subfield.coe_div,Subfield.coe_sub,Subfield.coe_one,
    Seam.val_pow, show ∀ k : ℕ, ((k : E) : ℂ) = (k : ℂ) from fun k => map_natCast E.subtype k] at hm
  obtain ⟨B,hB⟩ := Seam.geometric_tail_bound (Real.exp_pos f).le
    (Real.exp_lt_one_iff.mpr hf0) hu _ hM hm
  refine ⟨|B|+1, by positivity, ?_⟩
  have h1 := (Kepler.Moving.ratio_steps hp hl J).const_mul f
  have h2 := ((Kepler.Moving.quotient_ratio hu hp hd).mul_const (w:ℝ)).const_mul l
  rw [one_div, inv_mul_eq_div] at h2
  obtain ⟨mid,hlo,hhi⟩ := exists_between ((lt_div_iff₀ hr0).mp hf')
  filter_upwards [h1.eventually (gt_mem_nhds hlo), h2.eventually (lt_mem_nhds hhi)] with k hk1 hk2
  have hk : f * ((u (k+J) : ℝ) / u k) < l * (((u k / d : ℕ) : ℝ) / u k * w) := lt_trans hk1 hk2
  rw [div_mul_eq_mul_div, ← mul_div_assoc, ← mul_div_assoc,
    div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr (hp k))] at hk
  rw [norm_sub_rev,momPref_coe,moment]
  apply (hB (k+J)).trans
  apply mul_le_mul ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)) _
    (by positivity) (by positivity)
  conv_rhs => rw [← Real.exp_log (Seam.norm_pos_alpha ha)]
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Real.exp_le_exp, Nat.cast_mul,
    mul_comm _ f,mul_comm _ (Real.log _)]
  exact hk.le

theorem momZ_tail_shift (ha : a ≠ 0) (ha1 : ‖(a : ℂ)‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    {r : ℝ} (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r))
    {d J w : ℕ} (hd : 0 < d) (hw : (w : ℝ) / d < r ^ J) (s t : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ j,
      ‖(momZ a u s t (k+J) j : ℂ) - ![moment (a : ℂ) u s, moment (a : ℂ) u t] j‖ ≤
        C * ‖(a : ℂ)‖ ^ (u k / d * w) := by
  obtain ⟨C,hC,h1⟩ := momPref_tail_shift ha ha1 hu hp hl hd hw s
  obtain ⟨D,hD,h2⟩ := momPref_tail_shift ha ha1 hu hp hl hd hw t
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [h1,h2] with k hk1 hk2
  intro j
  fin_cases j
  · exact hk1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (by positivity))
  · exact hk2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity))
  
end
end SeamAI
