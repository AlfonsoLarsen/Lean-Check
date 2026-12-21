module

public import F.Tails

/-! Exponent perturbations of either sign can be absorbed into the
coefficients while keeping their relative logarithmic height sublinear. -/

@[expose] public section
open Filter Topology Height
namespace Fred

variable {E : Subfield ℂ} [NumberField E] {α : E}

private theorem shift_terms (ha : α ≠ 0) {d : ℕ} (hd : 2 ≤ d)
    {u : ℕ → ℕ} (hu : Tendsto (fun k => (u k : ℝ) / (d : ℝ)^k) atTop (𝓝 1)) :
    ∃ c : ℕ → E, (∀ k, c k ≠ 0) ∧
      Tendsto (fun k => logHeight₁ (c k) / (d : ℝ)^k) atTop (𝓝 0) ∧
      ∀ k, c k * α^(d^k) = α^(u k) := by
  let c : ℕ → E := fun k => α ^ ((u k : ℤ) - (d : ℤ)^k)
  refine ⟨c, fun k => zpow_ne_zero _ ha, ?_, ?_⟩
  · have hp : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have h := ((hu.sub_const 1).abs).mul_const (logHeight₁ α)
    rw [sub_self,abs_zero,zero_mul] at h
    refine h.congr fun k => ?_
    dsimp only [c]
    rw [logHeight₁_zpow, mul_div_right_comm, div_sub_one (pow_pos hp k).ne',
        abs_div, abs_of_pos (pow_pos hp k)]
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_natCast]
  · intro k
    dsimp only [c]
    rw [zpow_sub₀ ha, ← Nat.cast_pow, zpow_natCast, zpow_natCast, div_mul_cancel₀ _
      (pow_ne_zero _ ha)]


theorem shift_weighted (ha : α ≠ 0) {d : ℕ} (hd : 2 ≤ d)
    {u : ℕ → ℕ} (hu : Tendsto (fun k => (u k : ℝ) / (d : ℝ)^k) atTop (𝓝 1))
    {s : ℕ → E} (hs : ∀ k, s k ≠ 0)
    (hs' : Tendsto (fun k => logHeight₁ (s k) / (d : ℝ)^k) atTop (𝓝 0)) :
    ∃ c : ℕ → E, (∀ k, c k ≠ 0) ∧
      Tendsto (fun k => logHeight₁ (c k) / (d : ℝ)^k) atTop (𝓝 0) ∧
      value α d c = ∑' k, (s k : ℂ) * (α : ℂ) ^ (u k) := by
  obtain ⟨v,hv,ht,he⟩ := shift_terms ha hd hu
  refine ⟨fun k => s k * v k, fun k => mul_ne_zero (hs k) (hv k), ?_, ?_⟩
  · have h := hs'.add ht
    rw [zero_add] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun k => div_nonneg (zero_le_logHeight₁ _) (by positivity)) ?_
    intro k
    simp only [← add_div]
    exact div_le_div_of_nonneg_right (logHeight₁_mul_le _ _) (by positivity)
  · exact tsum_congr fun k => by rw [mul_assoc, he, Subfield.coe_mul, Seam.val_pow]

theorem shift_series (ha : α ≠ 0) {d : ℕ} (hd : 2 ≤ d)
    {u : ℕ → ℕ} (hu : Tendsto (fun k => (u k : ℝ) / (d : ℝ)^k) atTop (𝓝 1)) :
    ∃ c : ℕ → E, (∀ k, c k ≠ 0) ∧
      Tendsto (fun k => logHeight₁ (c k) / (d : ℝ)^k) atTop (𝓝 0) ∧
      value α d c = ∑' k, (α : ℂ) ^ (u k) := by
  obtain ⟨c,hc,ht,he⟩ := shift_terms ha hd hu
  exact ⟨c,hc,ht,tsum_congr fun k => by rw [he,Seam.val_pow]⟩

#print axioms shift_weighted
#print axioms shift_series

end Fred
