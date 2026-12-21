module

public import Star.NeighborEstimates
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! A moving affine sum with products preceding each summand. We estimate
the normalized residual itself, so that products do not multiply the cost
of every term in the prefix. -/

@[expose] public section

open Filter Topology Height Seam
namespace Star
noncomputable section

variable {E : Subfield ℂ} {u : ℕ → ℕ} {α : E} {r : ℝ}

def before (G : ℕ → E) (k : ℕ) := ∏ i ∈ Finset.range k, G i

def nested_y (s : E) (z G : ℕ → E) (k : ℕ) :=
  part s (fun i => z i * before G i) k / before G k

theorem nested_rec (s : E) (z G : ℕ → E) (hn : ∀ k, G k ≠ 0) (k : ℕ) :
    nested_y s z G k = z k + G k * nested_y s z G (k+1) := by
  have hb : before G k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  have hsucc : before G (k+1) = before G k * G k := Finset.prod_range_succ _ _
  simp only [nested_y, part, Finset.sum_range_succ, hsucc, ← div_div]
  rw [mul_div_cancel₀ _ (hn k), ← sub_sub, sub_div _ (z k * before G k), mul_div_cancel_right₀ _ hb]
  ring

theorem nested_height [NumberField E] (s : E) (z G : ℕ → E) (hn : ∀ k, G k ≠ 0)
    {T : ℝ} (hT : 0 ≤ T)
    (hh : ∀ k, logHeight₁ (z k) + logHeight₁ (G k) ≤ T * (u k : ℝ))
    (hp : ∀ k, 0 < u k) (hr : 1 < r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (nested_y s z G k) ≤ C * (u k : ℝ) := by
  let Y := nested_y s z G
  let w := (totalWeight E : ℝ) * Real.log 2
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  have h1 (k : ℕ) : (1:ℝ) ≤ u k := by exact_mod_cast hp k
  have hi (k : ℕ) :
      logHeight₁ (Y k) ≤ logHeight₁ s + (w+T) * ∑ i ∈ Finset.range k, (u i : ℝ) := by
    induction k with
    | zero => simp [Y,nested_y,part,before]
    | succ i ih =>
      have he : Y (i+1) = (Y i - z i) / G i := by
        rw [show Y i = z i + G i * Y (i+1) from nested_rec s z G hn i,
          add_sub_cancel_left, mul_div_cancel_left₀ _ (hn i)]
      rw [he, div_eq_mul_inv, Finset.sum_range_succ]
      refine (logHeight₁_mul_le _ _).trans ?_
      rw [logHeight₁_inv]
      refine (add_le_add (logHeight₁_sub_le _ _) le_rfl).trans ?_
      have hwi := le_mul_of_one_le_right hw (h1 i)
      change w + _ + _ + _ ≤ _
      linarith only [ih, hwi, hh i]
  obtain ⟨M,hM⟩ := Kepler.Plan.masa_prefijo hp hr hl
  have hpos : 0 < logHeight₁ s + 1 := add_pos_of_nonneg_of_pos (zero_le_logHeight₁ s) one_pos
  refine ⟨logHeight₁ s + 1 + (w+T)*M,
    add_pos_of_pos_of_nonneg hpos (mul_nonneg (add_nonneg hw hT) (Nat.cast_nonneg _)),
    fun k => (hi k).trans ?_⟩
  rw [add_mul (logHeight₁ s + 1), mul_assoc (w+T)]
  refine add_le_add ((le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right hpos.le (h1 k))) ?_
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hM k) (add_nonneg hw hT)

theorem nested_before_limit (G : ℕ → E) (hn : ∀ k, G k ≠ 0)
    (hG : Summable (fun k => ‖(G k:ℂ) - 1‖)) :
    ∃ p : ℂ, p ≠ 0 ∧ Tendsto (fun k => (before G k : ℂ)) atTop (𝓝 p) := by
  let f := fun k => (G k:ℂ) - 1
  have hne (k : ℕ) : 1 + f k ≠ 0 := by
    rw [show 1 + f k = (G k:ℂ) from add_sub_cancel _ _]
    exact fun h => hn k (Subtype.ext h)
  have hm := (multipliable_one_add_of_summable (f := f) hG).hasProd.tendsto_prod_nat
  refine ⟨_, tprod_one_add_ne_zero_of_summable hne hG, hm.congr fun k => ?_⟩
  change _ = E.subtype (∏ i ∈ Finset.range k, G i)
  rw [map_prod]
  simp only [f, add_sub_cancel, Subfield.subtype_apply]

theorem nested_bounded (ha1 : ‖(α:ℂ)‖ < 1) (hu : StrictMono u)
    (z G : ℕ → E) {c p : ℂ}
    (hz : Tendsto (fun k => ((z k / α ^ u k : E) : ℂ)) atTop (𝓝 c))
    (hp : Tendsto (fun k => (before G k : ℂ)) atTop (𝓝 p))
    (ha : α ≠ 0) :
    Summable (fun k => ((z k * before G k : E) : ℂ)) ∧
      ∃ B : ℝ, ∀ k, ‖(∑' i, ((z i * before G i : E) : ℂ)) -
        ∑ i ∈ Finset.range k, ((z i * before G i : E) : ℂ)‖ ≤
          B * ‖(α : ℂ)‖ ^ u k := by
  obtain ⟨B,hB⟩ := (hz.mul hp).norm.bddAbove_range
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB (Set.mem_range_self 0))
  have hterm (k : ℕ) : ‖((z k * before G k : E) : ℂ)‖ ≤ B * ‖(α:ℂ)‖ ^ u k := by
    have h : ‖((z k / α ^ u k : E) : ℂ) * (before G k : ℂ)‖ ≤ B := hB (Set.mem_range_self k)
    rw [Subfield.coe_div, div_mul_eq_mul_div, norm_div, val_pow, norm_pow,
      div_le_iff₀ (pow_pos (norm_pos_alpha ha) _)] at h
    exact h
  exact ⟨Summable.of_norm_bounded
    (((summable_geometric_of_lt_one (norm_nonneg _) ha1).comp_injective hu.injective).mul_left B)
    hterm, geometric_tail_bound (norm_nonneg _) ha1 hu _ hb hterm⟩

theorem nested_limit (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k) (hr : 1 < r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r))
    (s : E) (z G : ℕ → E) (hn : ∀ k, G k ≠ 0) {c : ℂ}
    (hz : Tendsto (fun k => ((z k / α ^ u k : E) : ℂ)) atTop (𝓝 c))
    (hG : Summable (fun k => ‖(G k:ℂ) - 1‖))
    (hs : (s:ℂ) = ∑' i, ((z i * before G i : E) : ℂ)) :
    Tendsto (fun k => ((nested_y s z G k / α ^ u k : E) : ℂ)) atTop (𝓝 c) := by
  obtain ⟨p,hp0,hp'⟩ := nested_before_limit G hn hG
  obtain ⟨_,B,hB⟩ := nested_bounded ha1 hu z G hz hp' ha
  let f := fun k => z k * before G k
  have he (k : ℕ) : ‖(part s f k : ℂ)‖ ≤ B * ‖(α:ℂ)‖ ^ u k := by
    change ‖E.subtype (s - ∑ i ∈ Finset.range k, f i)‖ ≤ _
    rw [map_sub, map_sum, Subfield.subtype_apply, hs]
    exact hB k
  have hzero : Tendsto (fun k => ((part s f (k+1) / α ^ u k : E) : ℂ)) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ha1).comp
      (neighbor_gap hu hp hr hl)
    have hlim := hpow.const_mul B
    rw [mul_zero] at hlim
    refine squeeze_zero_norm (fun k => ?_) hlim
    rw [Subfield.coe_div, norm_div, val_pow, norm_pow]
    refine (div_le_div_of_nonneg_right (he (k+1)) (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
    dsimp only [Function.comp_apply]
    rw [pow_sub₀ _ (norm_pos_alpha ha).ne' (hu.monotone (Nat.le_succ k)), div_eq_mul_inv,
      mul_assoc]
  have h := ((hz.mul hp').add hzero).div hp' hp0
  rw [add_zero,mul_div_cancel_right₀ _ hp0] at h
  refine h.congr fun k => ?_
  simp only [Pi.div_apply]
  rw [← Subfield.coe_mul, ← Subfield.coe_add, ← Subfield.coe_div,
    div_mul_eq_mul_div, ← add_div, div_right_comm]
  have heq : z k * before G k + part s f (k+1) = part s f k := by
    rw [part, part, Finset.sum_range_succ]
    unfold f
    ring
  rw [heq]
  rfl

end
end Star
