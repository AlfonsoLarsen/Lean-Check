module

public import Star.NeighborData

/-! Prefix heights and uniform tail normalization for consecutive Binet terms. -/

@[expose] public section

open Filter Topology Height Seam
namespace Star
noncomputable section

variable {E : Subfield ℂ} {u : ℕ → ℕ} {α : E} {r : ℝ}

/-- In particular any two successive *edges* have diverging exponent gap. -/
theorem neighbor_gap (hu : StrictMono u) (hp : ∀ k, 0 < u k) (hr : 1 < r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r)) :
    Tendsto (fun k => u (k+1) - u k) atTop atTop := by
  have htu : Tendsto (fun k => (u k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop
  have h := (hl.sub_const 1).pos_mul_atTop (sub_pos.mpr hr) htu
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine h.congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [Nat.cast_sub (show u k ≤ u (k+1) from (hu (Nat.lt_succ_self k)).le), sub_mul, one_mul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (hp k).ne')]

/-- Uniformity under an arbitrary sequence of moving signs. -/
theorem nsign_limit (ha0 : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    (hu : StrictMono u) (σ : ℕ → E) (hs : ∀ k, σ k = 1 ∨ σ k = -1) :
    Tendsto (fun k => nsign α u σ k / α ^ u k) atTop (𝓝 1) := by
  have hp : Tendsto (fun k => α ^ u k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := α) ha1).comp hu.tendsto_atTop
  have hsq : Tendsto (fun k => σ k * (α ^ u k)^2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => ‖(α ^ u k)^2‖) (fun k => ?_) ?_
    · rcases hs k with h|h <;> simp [h]
    · simpa using (hp.pow 2).norm
  have hden : Tendsto (fun k => 1 - σ k * (α ^ u k)^2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:E))).sub hsq
  have hinv := hden.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [nsign, div_right_comm, div_self (pow_ne_zero _ ha0), one_div]

theorem neighbor_term_bound (ha1 : ‖(α : ℂ)‖ < 1)
    (u : ℕ → ℕ) (σ : ℕ → E) (hs : ∀ k, σ k = 1 ∨ σ k = -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖((nsign α u σ k * nsign α u σ (k+1) : E) : ℂ)‖ ≤
      C * ‖(α:ℂ)‖ ^ (u k + u (k+1)) := by
  obtain ⟨C,hc,hC⟩ := sign_term_bound ha1 σ hs
  refine ⟨C*C, mul_nonneg hc hc, fun k => ?_⟩
  rw [Subfield.coe_mul, norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hC _ k) (hC _ (k+1)) (norm_nonneg _)
    (mul_nonneg hc (pow_nonneg (norm_nonneg _) _))

theorem neighbor_summable (ha1 : ‖(α : ℂ)‖ < 1)
    (hu : StrictMono u) (σ : ℕ → E) (hs : ∀ k, σ k = 1 ∨ σ k = -1) :
    Summable (fun k => ((nsign α u σ k * nsign α u σ (k+1) : E) : ℂ)) := by
  have hv : StrictMono (fun k => u k + u (k+1)) :=
    fun _ _ h => Nat.add_lt_add (hu h) (hu (Nat.succ_lt_succ h))
  obtain ⟨C,_,hC⟩ := neighbor_term_bound ha1 u σ hs
  exact Summable.of_norm_bounded
    (((summable_geometric_of_lt_one (norm_nonneg _) ha1).comp_injective hv.injective).mul_left C)
    hC

theorem neighbor_tail_limit (ha0 : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k) (hr : 1 < r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r))
    (σ : ℕ → E) (hs : ∀ k, σ k = 1 ∨ σ k = -1) (S : E)
    (hS : (S : ℂ) = ∑' k, ((nsign α u σ k * nsign α u σ (k+1) : E) : ℂ)) :
    Tendsto (fun k => ((part S (fun i => nsign α u σ i * nsign α u σ (i+1)) k /
      α ^ (u k + u (k+1)) : E) : ℂ)) atTop (𝓝 1) := by
  let v := fun k => u k + u (k+1)
  let z := fun k => nsign α u σ k * nsign α u σ (k+1)
  have hv : StrictMono v := fun _ _ h => Nat.add_lt_add (hu h) (hu (Nat.succ_lt_succ h))
  have hd : Tendsto (fun k => v (k+1) - v k) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) (neighbor_gap hu hp hr hl)
    have h1 : u (k+1) < u (k+1+1) := hu (Nat.lt_succ_self (k+1))
    dsimp [v]
    omega
  have h₁ := nsign_limit ha0 ha1 hu σ hs
  have ht : Tendsto (fun k => z k / α ^ v k) atTop (𝓝 1) := by
    have h := h₁.mul (h₁.comp (tendsto_add_atTop_nat 1))
    rw [mul_one] at h
    refine h.congr' (Eventually.of_forall fun k => ?_)
    simp only [z, v, Function.comp_apply, div_mul_div_comm, pow_add]
  obtain ⟨C,hc,hC⟩ := neighbor_term_bound ha1 u σ hs
  obtain ⟨M,hM⟩ := geometric_tail_bound (norm_nonneg _) ha1 hv
    (fun k => (z k : ℂ)) hc hC
  have he (k : ℕ) : ‖part S z k‖ ≤ M * ‖(α : ℂ)‖ ^ v k := by
    change ‖(↑(part S z k) : ℂ)‖ ≤ _
    rw [part, Subfield.coe_sub, hS,
      show (↑(∑ i ∈ Finset.range k, z i : E) : ℂ) =
         ∑ i ∈ Finset.range k, (z i : ℂ) from map_sum E.subtype _ _]
    exact hM k
  have h₂ : Tendsto (fun k => part S z (k+1) / α ^ v k) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ha1).comp hd
    have hlim := hpow.const_mul M
    rw [mul_zero] at hlim
    refine squeeze_zero_norm (fun k => ?_) hlim
    rw [norm_div, norm_pow]
    refine (div_le_div_of_nonneg_right (he (k+1)) (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
    change M * ‖(α:ℂ)‖ ^ v (k+1) / ‖(α:ℂ)‖ ^ v k =
      M * ‖(α:ℂ)‖ ^ (v (k+1) - v k)
    rw [pow_sub₀ _ (norm_pos_alpha ha0).ne' (hv (Nat.lt_succ_self k)).le, div_eq_mul_inv,
      mul_assoc]
  have h := ht.add h₂
  rw [add_zero] at h
  have h' : Tendsto (fun k => part S z k / α ^ v k) atTop (𝓝 1) := by
    refine h.congr' (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [← add_div, part, part, Finset.sum_range_succ]
    ring
  have hco := (continuous_subtypeVal (p := fun x : ℂ => x ∈ E)).continuousAt.tendsto.comp h'
  exact hco


variable [NumberField E]

theorem nsign_height (α : E) (hp : ∀ k, 0 < u k)
    (σ : ℕ → E) (hs : ∀ k, σ k = 1 ∨ σ k = -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, logHeight₁ (nsign α u σ k) ≤ C * u k := by
  let w := (totalWeight E : ℝ) * Real.log 2
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  refine ⟨w + 3 * logHeight₁ α,
    add_nonneg hw (mul_nonneg (by norm_num) (zero_le_logHeight₁ _)), fun i => ?_⟩
  have hzi : logHeight₁ (σ i) = 0 := by rcases hs i with h|h <;> simp [h]
  have hwi : w ≤ w * u i :=
    le_mul_of_one_le_right hw (by exact_mod_cast hp i)
  rw [nsign, div_eq_mul_inv]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  have hden := (logHeight₁_sub_le (1 : E) (σ i * (α ^ u i) ^ 2)).trans
    (add_le_add le_rfl (logHeight₁_mul_le _ _))
  rw [logHeight₁_one, hzi, zero_add, add_zero, logHeight₁_pow, logHeight₁_pow] at hden
  rw [logHeight₁_pow]
  unfold w at *
  push_cast at hden
  linarith only [hwi, hden]

theorem neighbor_height (α S : E)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k) (hr : 1 < r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r))
    (σ : ℕ → E) (hs : ∀ k, σ k = 1 ∨ σ k = -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁
      (part S (fun i => nsign α u σ i * nsign α u σ (i+1)) k) ≤ C * (u k : ℝ) := by
  obtain ⟨B,hB⟩ := hl.bddAbove_range
  have hub (k : ℕ) : (u (k+1) : ℝ) ≤ B * u k :=
    (div_le_iff₀ (Nat.cast_pos.mpr (hp k))).mp (hB (Set.mem_range_self k))
  obtain ⟨C,hc,hC⟩ := nsign_height α hp σ hs
  have hpos : 0 ≤ B := (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
    (show (u (0+1) : ℝ) / u 0 ≤ B from hB (Set.mem_range_self 0))
  refine prefix_budget_of_bound S _ (T := C + C*B) (add_nonneg hc (mul_nonneg hc hpos))
    (fun i => ?_) hu hp hr hl
  rw [add_mul, mul_assoc]
  exact (logHeight₁_mul_le _ _).trans (add_le_add (hC i)
    ((hC (i+1)).trans (mul_le_mul_of_nonneg_left (hub i) hc)))

end
end Star
