module
public import Star.MasksBounds
public import Mathlib.Algebra.Polynomial.Roots

/-! Sublinear-height weights for Lambert rows. -/

@[expose] public section
open Height Filter Topology Seam Polynomial
namespace SeamAI
noncomputable section

variable {E : Subfield ℂ} [NumberField E] {u : ℕ → ℕ} {α : E} {w : ℕ → E}

def Light (u : ℕ → ℕ) (w : ℕ → E) : Prop :=
  Tendsto (fun k => logHeight₁ (w k) / (u k : ℝ)) atTop (𝓝 0)

theorem light_poly (p : Polynomial E) (hu : StrictMono u) :
    Light u (fun k => p.eval (u k : E)) := by
  have hm : Tendsto (fun k => (u k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop
  have hn : Light u (fun k => (u k : E)) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hm).const_mul
      (totalWeight E : ℝ)
    rw [mul_zero] at h
    refine squeeze_zero (fun k => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _))
      (fun k => ?_) h
    simp only [Function.comp_apply, id_eq, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    simpa using logHeight₁_sum_le (Finset.range (u k)) (fun _ => (1:E))
  have hc (c : ℝ) : Tendsto (fun k => c / (u k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hm
  unfold Light at *
  induction p using Polynomial.induction_on' with
  | add P Q ih iq =>
    simp only [eval_add]
    have h := ((hc ((totalWeight E : ℝ) * Real.log 2)).add ih).add iq
    simp only [zero_add] at h
    refine squeeze_zero (fun k => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _))
      (fun k => ?_) h
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (logHeight₁_add_le _ _) (Nat.cast_nonneg _)
  | monomial i c =>
    simp only [eval_monomial]
    have h := (hc (logHeight₁ c)).add (hn.const_mul (i : ℝ))
    rw [mul_zero, add_zero] at h
    refine squeeze_zero (fun k => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _))
      (fun k => ?_) h
    rw [← mul_div_assoc, ← add_div, ← logHeight₁_pow]
    exact div_le_div_of_nonneg_right (logHeight₁_mul_le _ _) (Nat.cast_nonneg _)

omit [NumberField E] in
theorem eval_ne_eventually {p : Polynomial E} (hp : p ≠ 0) (hu : StrictMono u) :
    ∀ᶠ k in atTop, p.eval (u k : E) ≠ 0 := by
  have ht := ((Nat.cast_injective (R := E)).comp hu.injective).tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at ht
  exact ht.eventually (eventually_eval_ne_zero_cofinite hp)

def row (α : E) (u : ℕ → ℕ) (w : ℕ → E) (k : ℕ) : E :=
  w k * (α ^ u k / (1 - α ^ u k))

theorem Light.budget (hw : Light u w)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    {r : ℝ} (hr : 1 < r) (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 r))
    (s : E) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (part s (row α u w) k) ≤ C * (u k : ℝ) := by
  obtain ⟨C,hC⟩ := hw.bddAbove_range
  obtain ⟨A,hA,hT⟩ := SeamStar.mask_height (fun _ : Unit => X) (fun _ => 1-X) α
  refine prefix_budget_of_bound s _ (add_nonneg (le_max_right C 0) hA) ?_ hu hp hr hl
  intro k
  rw [add_mul]
  apply (logHeight₁_mul_le _ _).trans
  refine add_le_add ((div_le_iff₀ (Nat.cast_pos.mpr (hp k))).mp
    ((hC (Set.mem_range_self k)).trans (le_max_left ..))) ?_
  simpa using hT () (u k) (hp k)

/-- The exponential order is unchanged, with an arbitrarily small slack. -/
theorem Light.major (hw : Light u w)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    {d : ℝ} (hd : Real.log ‖(α:ℂ)‖ < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k,
      ‖((row α u w k : E):ℂ)‖ ≤ C * (Real.exp d) ^ u k := by
  have hm : Tendsto (fun k => (u k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop
  let l := Real.log ‖(α:ℂ)‖
  have h : Tendsto (fun k => logHeight₁ (w k) + (l-d) * (u k : ℝ)) atTop atBot := by
    have hlim := (hw.add_const (l-d)).neg_mul_atTop
      (by rw [zero_add]; exact sub_neg.mpr hd) hm
    refine hlim.congr (fun k => ?_)
    rw [add_mul, div_mul_cancel₀ _ ((Nat.cast_pos.mpr (hp k) : (0:ℝ) < u k).ne')]
  obtain ⟨M,hM⟩ := bddAbove_range_of_tendsto_atTop_atBot h
  obtain ⟨B,hB,hterm⟩ := series_term_bound (P := (X : Polynomial E)) (Q := 1-X)
    (by simp) (by simp) ha1
  refine ⟨Real.exp M * B, mul_nonneg (Real.exp_pos _).le hB, ?_⟩
  intro k
  have hz : ‖((α ^ u k / (1 - α ^ u k) : E):ℂ)‖ ≤ B * ‖(α:ℂ)‖ ^ u k := by
    simpa using hterm (u k)
  rw [row, Subfield.coe_mul, norm_mul]
  apply (mul_le_mul (norm_le_exp_height _) hz (norm_nonneg _) (Real.exp_pos _).le).trans
  rw [mul_left_comm, mul_right_comm _ B, mul_comm _ B]
  apply mul_le_mul_of_nonneg_left _ hB
  have ht : ‖(α:ℂ)‖ = Real.exp l := (Real.exp_log (norm_pos_alpha ha)).symm
  rw [ht, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hMk : logHeight₁ (w k) + (l-d) * (u k : ℝ) ≤ M := hM (Set.mem_range_self k)
  linarith

theorem Light.summable (hw : Light u w)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) :
    Summable (fun k => ((row α u w k : E):ℂ)) := by
  obtain ⟨d, hd, hd'⟩ := exists_between (Real.log_neg (norm_pos_alpha ha) ha1)
  obtain ⟨C,_,hC⟩ := hw.major hu hp ha ha1 hd
  exact Summable.of_norm_bounded
    (((summable_geometric_of_lt_one (Real.exp_pos d).le (Real.exp_lt_one_iff.mpr hd')).comp_injective
      hu.injective).mul_left C) hC

theorem Light.tail (hw : Light u w) (hne : ∀ᶠ k in atTop, w k ≠ 0)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    {r : ℝ} (hr : 1 < r) (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 r))
    (s : E) (hs : (s:ℂ) = ∑' k, ((row α u w k : E):ℂ)) :
    Tendsto (fun k => ((part s (row α u w) k / (w k * α ^ u k) : E) : ℂ))
      atTop (𝓝 1) := by
  let l := Real.log ‖(α:ℂ)‖
  have hneg : l < 0 := Real.log_neg (norm_pos_alpha ha) ha1
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hdr : l < l / r := (lt_div_iff₀ hr0).mpr (by nlinarith)
  obtain ⟨d,hd,hd'⟩ := exists_between hdr
  have hd0 := hd'.trans (div_neg_of_neg_of_pos hneg hr0)
  have hlt : d * r < l := (lt_div_iff₀ hr0).mp hd'
  obtain ⟨C,hC,hb⟩ := hw.major hu hp ha ha1 hd
  obtain ⟨M,hM⟩ := geometric_tail_bound (Real.exp_pos d).le (Real.exp_lt_one_iff.mpr hd0)
    hu _ hC hb
  let z := row α u w
  have hz (k : ℕ) : ‖part s z k‖ ≤ M * (Real.exp d) ^ u k := by
    change ‖(↑(part s z k) : ℂ)‖ ≤ _
    rw [part, Subfield.coe_sub, hs, show (↑(∑ i ∈ Finset.range k, z i : E) : ℂ) =
         ∑ i ∈ Finset.range k, (z i : ℂ) from map_sum E.subtype _ _]
    exact hM k
  have hm : Tendsto (fun k => (u k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop
  have hlim : Tendsto (fun k => logHeight₁ (w k) + (u (k+1):ℝ)*d - (u k:ℝ)*l)
      atTop atBot := by
    have h := ((hw.add (hl.mul_const d)).sub_const l).neg_mul_atTop (by linarith) hm
    refine h.congr (fun k => ?_)
    have h0 : (u k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hp k)).ne'
    field_simp
  have ht : Tendsto (fun k => part s z (k+1) / (w k * α ^ u k)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp hlim).const_mul M
    rw [mul_zero] at h
    refine squeeze_zero_norm (fun k => ?_) h
    have hinv : ‖(w k)⁻¹‖ ≤ Real.exp (logHeight₁ (w k)) := by
      change ‖(↑((w k)⁻¹) : ℂ)‖ ≤ _
      simpa only [logHeight₁_inv] using norm_le_exp_height (w k)⁻¹
    rw [norm_div, norm_mul, norm_pow, ← div_div, div_eq_mul_inv (‖part _ _ _‖), ← norm_inv]
    refine (div_le_div_of_nonneg_right (mul_le_mul (hz (k+1)) hinv (norm_nonneg _)
      ((norm_nonneg _).trans (hz (k+1)))) (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
    have he : ‖α‖ = Real.exp l := (Real.exp_log (norm_pos_alpha ha)).symm
    dsimp only [Function.comp_apply]
    rw [he, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Real.exp_sub, Real.exp_add]
    ring
  have ha' : Tendsto (fun k => α ^ u k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := α) ha1).comp hu.tendsto_atTop
  have hres := ((tendsto_const_nhds (x := (1:E))).div (ha'.const_sub 1)
    (by simp)).add ht
  rw [sub_zero,div_one,add_zero] at hres
  have h' : Tendsto (fun k => part s z k / (w k * α ^ u k)) atTop (𝓝 1) := by
    refine hres.congr' ?_
    filter_upwards [hne] with k hk
    have he : part s z k = z k + part s z (k+1) := by
      simp only [part,Finset.sum_range_succ]; ring
    rw [he,add_div]
    congr 1
    unfold z row
    rw [mul_div_mul_left _ _ hk, div_right_comm, div_self (pow_ne_zero _ ha)]
    rfl
  exact (continuous_subtypeVal (p := fun x : ℂ => x ∈ E)).continuousAt.tendsto.comp h'

end
end SeamAI
