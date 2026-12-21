module
public import Star.Profile

/-! From an arithmetic obstruction for a sequence of fresh coordinates
to a transcendence theorem for a power sum along the full sequence. -/

@[expose] public section
open Seam Filter Topology Height IntermediateField
namespace Star
variable {E : Subfield ℂ} {u : ℕ → ℕ} {α : E}

theorem powers_profile_budget [NumberField E] (s : E) (α : E)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (hm : ∃ M : ℕ, ∀ k, ∑ i ∈ Finset.range k, u i ≤ M*u k) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (part s (fun i => α ^ u i) k) ≤ C * u k := by
  obtain ⟨M,hM⟩ := hm
  let w := (totalWeight E : ℝ)
  let a := w * Real.log 2 + logHeight₁ s
  have hw : 0 ≤ w := Nat.cast_nonneg _
  have ha : 0 ≤ a := add_nonneg (mul_nonneg hw (Real.log_nonneg one_le_two))
    (zero_le_logHeight₁ _)
  have hac : 0 < a + 1 := by linarith
  refine ⟨a + 1 + (w + (M:ℝ)*logHeight₁ α), add_pos_of_pos_of_nonneg hac
    (add_nonneg hw (mul_nonneg (Nat.cast_nonneg _) (zero_le_logHeight₁ _))), fun k => ?_⟩
  have hk : (1 : ℝ) ≤ u k := by exact_mod_cast hp k
  have hlog : Real.log ((Finset.range k).card : ℝ) ≤ u k := by
    rw [Finset.card_range]
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hu.le_apply)
  rw [add_mul (a+1)]
  refine (logHeight₁_sub_le _ _).trans (add_le_add
    ((le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right hac.le hk)) ?_)
  refine (logHeight₁_sum_le (Finset.range k) (fun i => α ^ u i)).trans ?_
  rw [add_mul w]
  refine add_le_add (mul_le_mul_of_nonneg_left hlog hw) ?_
  simp only [logHeight₁_pow, ← Finset.sum_mul]
  rw [mul_right_comm (M:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM k) (zero_le_logHeight₁ _)

theorem powers_profile_limit (ha0 : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (hu : StrictMono u)
    (hd : Tendsto (fun k => u (k+1) - u k) atTop atTop)
    (s : E) (hs : (s:ℂ) = ∑' k, (α:ℂ) ^ u k) :
    Tendsto (fun k => ((part s (fun i => α ^ u i) k / α ^ u k : E) : ℂ)) atTop (𝓝 1) := by
  let z := fun i => α ^ u i
  obtain ⟨M,hM⟩ := geometric_tail_bound (norm_nonneg _) ha1 hu
    (fun k => (α:ℂ) ^ u k) zero_le_one (fun _ => by rw [norm_pow, one_mul])
  have he (k : ℕ) : ‖part s z k‖ ≤ M * ‖(α : ℂ)‖ ^ u k := by
    change ‖(↑(part s z k) : ℂ)‖ ≤ _
    rw [part, Subfield.coe_sub, hs,
      show (↑(∑ i ∈ Finset.range k, z i : E) : ℂ) =
         ∑ i ∈ Finset.range k, (z i : ℂ) from map_sum E.subtype _ _]
    simpa only [z, val_pow] using hM k
  have h₂ : Tendsto (fun k => part s z (k+1) / α ^ u k) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ha1).comp hd
    have hlim := hpow.const_mul M
    rw [mul_zero] at hlim
    refine squeeze_zero_norm (fun k => ?_) hlim
    rw [norm_div, norm_pow]
    refine (div_le_div_of_nonneg_right (he (k+1)) (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
    change M * ‖(α:ℂ)‖ ^ u (k+1) / ‖(α:ℂ)‖ ^ u k =
      M * ‖(α:ℂ)‖ ^ (u (k+1) - u k)
    rw [pow_sub₀ _ (norm_pos_alpha ha0).ne' (hu (Nat.lt_succ_self k)).le, div_eq_mul_inv,
      mul_assoc]
  have h := h₂.const_add (1:E)
  rw [add_zero] at h
  have h' : Tendsto (fun k => part s z k / α ^ u k) atTop (𝓝 1) := by
    refine h.congr' (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [← div_self (pow_ne_zero (u k) ha0), ← add_div, part, part, Finset.sum_range_succ]
    unfold z
    ring
  exact (continuous_subtypeVal (p := fun x : ℂ => x ∈ E)).continuousAt.tendsto.comp h'

theorem powers_profile_of_goal (goal : PowersProfileGoal)
    (α : ℂ) (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (u N : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (hN : StrictMono N) (hf : Fresh u N)
    (hm : ∃ M : ℕ, ∀ k, ∑ i ∈ Finset.range k, u i ≤ M*u k)
    (hd : Tendsto (fun k => u (k+1) - u k) atTop atTop) :
    Transcendental ℚ (∑' k, α ^ u k) := by
  intro hsum
  let s := ∑' k, α ^ u k
  let F := IntermediateField.adjoin ℚ ({α,s} : Set ℂ)
  have : FiniteDimensional ℚ F := finiteDimensional_adjoin_pair ha.isIntegral hsum.isIntegral
  let E := F.toSubfield
  let _ : NumberField E := (show NumberField F from {})
  let x : E := ⟨α, mem_adjoin_pair_left ℚ α s⟩
  let y : E := ⟨s, mem_adjoin_pair_right ℚ α s⟩
  have hx : x ≠ 0 := fun h => ha0 (congrArg (fun a : E => (a : ℂ)) h)
  have hx1 : ‖(x:ℂ)‖ < 1 := ha1
  refine goal hu hp hN hf hx hx1 (part y (fun i => x ^ u i)) ?_
    (powers_profile_budget y x hu hp hm) (powers_profile_limit hx hx1 hu hd y rfl)
  intro k
  simp only [part, Finset.sum_range_succ]
  ring

end Star
