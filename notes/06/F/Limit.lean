module
public import F.Window
public import AI.Limit

/-! A rational polynomial vanishing on a finite list of Fredholm values
vanishes to arbitrarily high order on the shifted prefixes. -/

@[expose] public section
open Height Filter Topology Seam Kepler.Moving MvPolynomial SeamAI
namespace Fred
noncomputable section

variable {ι : Type} [Fintype ι] {E : Subfield ℂ} [NumberField E] {α : E}
  {U : Ultrafilter ℕ} {u : ℕ → ℕ} [CharZero (H U E)]

omit [NumberField E] [Fintype ι] [CharZero (H U E)] in
private theorem shift_order (hu : ∀ k, 0 < u k)
    {d : ℕ} {n : ℕ → ℕ} (hd : 2 ≤ d)
    (hs : Tendsto (fun k => (d:ℝ)^(n k)/(u k:ℝ)) atTop (𝓝 1))
    {N j : ℕ} (hj : 4 * N ≤ j) :
    ∀ᶠ k in atTop, u k / 1 * N ≤ d^(n k + j) / 2 := by
  filter_upwards [hs.eventually (le_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with k hk
  have hle : (1:ℝ)/2 ≤ (d:ℝ)^(n k)/(u k:ℝ) := hk
  rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr (hu k)), one_mul] at hle
  have hku : u k ≤ d^(n k) * 2 := by exact_mod_cast hle
  have hjd : 4 * N ≤ d^j :=
    hj.trans ((show j < 2^j from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hd j))
  rw [Nat.div_one, Nat.le_div_iff_mul_le (by decide : 0 < 2), pow_add]
  calc
    u k * N * 2 ≤ d^(n k) * 2 * N * 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hku)
    _ = d^(n k) * (4 * N) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hjd

theorem final_scaled (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    {d : ι → ℕ} {n : ι → ℕ → ℕ} {c : ι → ℕ → E} (hd : ∀ i, 2 ≤ d i)
    (hc : ∀ i, Tendsto (fun k => logHeight₁ (c i k) / (d i:ℝ)^k) atTop (𝓝 0))
    (_hn : ∀ i, Tendsto (n i) atTop atTop)
    (hs : ∀ i, Tendsto (fun k => (d i:ℝ)^(n i k)/(u k:ℝ)) atTop (𝓝 1))
    (P : MvPolynomial ι ℚ) (hP : aeval (fun i => value α (d i) (c i)) P = 0) (N : ℕ) :
    ∀ᶠ j in atTop, Scaled (S g E) (scale U α u 1) N
      (aeval (fun i => Z U α (d i) (c i) (fun k => n i k+j)) P) := by
  choose C hC hbound using fun i => pref_tail ha ha1 (hd i) (hc i)
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  filter_upwards [eventually_ge_atTop (4*N)] with j hj
  refine signs_scaled_limit g ha ha1 Nat.one_pos (C := B)
    (z := fun i k => pref α (d i) (c i) (n i k+j)) ?_ P hP
  intro i
  filter_upwards [shift_order g.pos (hd i) (hs i) hj] with k hk
  apply (hbound i (n i k+j)).trans
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) ha1.le hk)
    (hC i).le).trans (mul_le_mul_of_nonneg_right (hB (Set.mem_range_self i))
      (pow_nonneg (norm_nonneg _) _))

end
end Fred
