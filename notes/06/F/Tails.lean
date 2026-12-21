module
public import AI.ManyCompression
public import Seam.Series

/-! Fredholm series at an algebraic argument. Bounds hold globally on all
prefixes, without a finite-range hypothesis on the coefficients. -/

@[expose] public section

open Height Filter Topology Seam
namespace Fred
noncomputable section

variable {E : Subfield ℂ}

def pref (α : E) (d : ℕ) (c : ℕ → E) (n : ℕ) : E :=
  ∑ j ∈ Finset.range n, c j * α ^ (d ^ j)

def value (α : E) (d : ℕ) (c : ℕ → E) : ℂ :=
  ∑' j, ((c j * α ^ (d ^ j) : E) : ℂ)

theorem pref_step (α : E) (d : ℕ) (c : ℕ → E) (n : ℕ) :
    pref α d c (n+1) = pref α d c n + c n * α ^ (d ^ n) := by
  exact Finset.sum_range_succ _ _

theorem pref_coe (α : E) (d : ℕ) (c : ℕ → E) (n : ℕ) :
    (pref α d c n : ℂ) = ∑ j ∈ Finset.range n, ((c j * α ^ (d ^ j) : E) : ℂ) := by
  exact map_sum E.subtype (fun j => c j * α ^ (d ^ j)) _

variable [NumberField E] {α : E} {d : ℕ} {c : ℕ → E}

theorem pref_budget (hd : 2 ≤ d)
    (hc : Tendsto (fun n => logHeight₁ (c n) / (d:ℝ)^n) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, logHeight₁ (pref α d c n) ≤ C * (d:ℝ)^n := by
  have hd₁ : 1 < d := hd
  have hd₀ : 0 < d := zero_lt_one.trans hd₁
  obtain ⟨M,hM⟩ := hc.bddAbove_range
  have hh (j : ℕ) :
      logHeight₁ (c j * α ^ (d ^ j)) ≤ (max M 0 + logHeight₁ α) * (↑(d ^ j) : ℝ) := by
    apply (logHeight₁_mul_le _ _).trans
    rw [logHeight₁_pow, add_mul, Nat.cast_pow, mul_comm (logHeight₁ α)]
    exact add_le_add ((div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hd₀) j)).mp
      ((hM (Set.mem_range_self j)).trans (le_max_left ..))) le_rfl
  have hrat : Tendsto (fun n : ℕ => ((d ^ (n+1) : ℕ) : ℝ) / ((d ^ n : ℕ) : ℝ))
      atTop (𝓝 (d : ℝ)) := by
    refine tendsto_const_nhds.congr fun n => ?_
    rw [Nat.cast_pow, Nat.cast_pow, pow_succ, mul_comm, mul_div_cancel_right₀]
    positivity
  simpa only [pref, zero_sub, logHeight₁_neg, Nat.cast_pow] using
    prefix_budget_of_bound (0:E) (fun j => c j * α ^ (d ^ j))
      (u := fun j => d ^ j) (add_nonneg (le_max_right M 0) (zero_le_logHeight₁ α))
      hh (pow_right_strictMono₀ hd₁) (fun _ => pow_pos hd₀ _)
      (show 1 < (d:ℝ) by exact_mod_cast hd₁) hrat

/-- Uniform bound on the summands at any fixed strictly weaker exponential rate. -/
theorem term_bound (ha : α ≠ 0) (hd : 2 ≤ d)
    (hc : Tendsto (fun n => logHeight₁ (c n) / (d:ℝ)^n) atTop (𝓝 0))
    {b : ℝ} (hb : Real.log ‖(α:ℂ)‖ < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖((c n * α ^ (d ^ n) : E) : ℂ)‖ ≤ C * Real.exp b ^ (d ^ n) := by
  have hd₁ : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d from hd)
  let a := Real.log ‖(α:ℂ)‖
  have h : Tendsto (fun n => logHeight₁ (c n) + (a-b) * (d:ℝ)^n) atTop atBot := by
    have hlim := (hc.add_const (a-b)).neg_mul_atTop
      (by rw [zero_add]; exact sub_neg.mpr hb) (tendsto_pow_atTop_atTop_of_one_lt hd₁)
    have hd₀ := zero_lt_one.trans hd₁
    refine hlim.congr fun n => ?_
    rw [add_mul, div_mul_cancel₀ _ (pow_pos hd₀ n).ne']
  obtain ⟨M,hM⟩ := bddAbove_range_of_tendsto_atTop_atBot h
  refine ⟨Real.exp M, (Real.exp_pos _).le, fun n => ?_⟩
  rw [Subfield.coe_mul, val_pow, norm_mul, norm_pow]
  apply (mul_le_mul_of_nonneg_right (norm_le_exp_height (c n))
    (pow_nonneg (norm_nonneg _) (d^n))).trans
  have ht : ‖(α:ℂ)‖ = Real.exp a := (Real.exp_log (norm_pos_alpha ha)).symm
  rw [ht, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Nat.cast_pow]
  have hMn : logHeight₁ (c n) + (a-b) * (d:ℝ)^n ≤ M := hM (Set.mem_range_self n)
  linarith only [hMn]

theorem series_summable (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (hd : 2 ≤ d)
    (hc : Tendsto (fun n => logHeight₁ (c n) / (d:ℝ)^n) atTop (𝓝 0)) :
    Summable (fun n => ((c n * α ^ (d ^ n) : E) : ℂ)) := by
  obtain ⟨b,hb,hb'⟩ := exists_between (Real.log_neg (norm_pos_alpha ha) ha1)
  obtain ⟨C,_,hC⟩ := term_bound ha hd hc hb
  exact Summable.of_norm_bounded
    (((summable_geometric_of_lt_one (Real.exp_pos b).le (Real.exp_lt_one_iff.mpr hb')).comp_injective
     (pow_right_strictMono₀ (show 1 < d from hd)).injective).mul_left C) hC

theorem pref_limit (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (hd : 2 ≤ d)
    (hc : Tendsto (fun n => logHeight₁ (c n) / (d:ℝ)^n) atTop (𝓝 0)) :
    Tendsto (fun n => (pref α d c n : ℂ)) atTop (𝓝 (value α d c)) :=
  (series_summable ha ha1 hd hc).hasSum.tendsto_sum_nat.congr fun n => (pref_coe α d c n).symm

theorem pref_tail (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (hd : 2 ≤ d)
    (hc : Tendsto (fun n => logHeight₁ (c n) / (d:ℝ)^n) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, ‖(pref α d c n : ℂ) - value α d c‖ ≤ C * ‖(α:ℂ)‖ ^ (d^n / 2) := by
  let a := Real.log ‖(α:ℂ)‖
  have ha₀ : a < 0 := Real.log_neg (norm_pos_alpha ha) ha1
  obtain ⟨M,hM,hm⟩ := term_bound ha hd hc (b:=a/2) (show a < a/2 by linarith)
  obtain ⟨B,hB⟩ := geometric_tail_bound (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (show a/2 < 0 by linarith))
    (pow_right_strictMono₀ (show 1 < d from hd)) _ hM hm
  refine ⟨|B|+1, by positivity, fun n => ?_⟩
  rw [norm_sub_rev, pref_coe, value]
  apply (hB n).trans
  apply mul_le_mul ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)) _
    (by positivity) (by positivity)
  have ht : ‖(α:ℂ)‖ = Real.exp a := (Real.exp_log (norm_pos_alpha ha)).symm
  rw [ht, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Real.exp_le_exp]
  have hdiv : ((d^n / 2 : ℕ) : ℝ) * 2 ≤ ((d^n : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (d^n) 2
  linarith only [mul_le_mul_of_nonpos_right hdiv ha₀.le]

end
end Fred
