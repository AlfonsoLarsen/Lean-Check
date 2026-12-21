module

public import Star.ProductTail

/-! Linear height budget and normalized tail in a single number field. -/

@[expose] public section
open Filter Topology Height
namespace Star
variable {E : Subfield ℂ} [NumberField E] {u : ℕ → ℕ} {r : ℝ}

theorem product_budget (s : E) (z : ℕ → E) {T : ℝ}
    (hT : 0 ≤ T) (hz : ∀ i, logHeight₁ (z i) ≤ T * (u i : ℝ))
    (hp : ∀ k, 0 < u k) (hr : 1 < r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (s / ∏ i ∈ Finset.range k, (1 + z i) - 1) ≤
      C * (u k : ℝ) := by
  obtain ⟨U,hU⟩ := Kepler.Plan.masa_prefijo hp hr hl
  let w := (totalWeight E : ℝ) * Real.log 2
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  have hwT := add_nonneg hw hT
  let a := w + logHeight₁ s
  have ha : 0 ≤ a := add_nonneg hw (zero_le_logHeight₁ _)
  have hac : 0 < a + 1 := by linarith
  refine ⟨a + 1 + (w + T) * U, add_pos_of_pos_of_nonneg hac
    (mul_nonneg hwT (Nat.cast_nonneg _)), fun k => ?_⟩
  have h1 (i : ℕ) : (1 : ℝ) ≤ u i := by exact_mod_cast hp i
  have hterm (i : ℕ) : logHeight₁ (1 + z i) ≤ (w+T) * u i := by
    refine (logHeight₁_add_le _ _).trans ?_
    rw [logHeight₁_one, add_zero, add_mul]
    exact add_le_add (le_mul_of_one_le_right hw (h1 i)) (hz i)
  have hprod : logHeight₁ (∏ i ∈ Finset.range k, (1 + z i)) ≤ (w + T) * U * (u k : ℝ) := by
    refine (logHeight₁_prod_le (Finset.range k) (fun i => 1 + z i)).trans
      ((Finset.sum_le_sum (s := Finset.range k) (fun i _ => hterm i)).trans ?_)
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hU k) hwT
  rw [div_eq_mul_inv]
  refine (logHeight₁_sub_le _ _).trans ?_
  rw [logHeight₁_one, add_zero]
  refine (add_le_add le_rfl (logHeight₁_mul_le _ _)).trans ?_
  rw [logHeight₁_inv, ← add_assoc, add_mul]
  exact add_le_add ((le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right hac.le (h1 k))) hprod

omit [NumberField E] in
theorem product_recurrence (s : E) (z : ℕ → E) (h : ∀ i, 1 + z i ≠ 0) (k : ℕ) :
    s / (∏ i ∈ Finset.range k, (1 + z i)) - 1 =
    z k + (1 + z k) * (s / (∏ i ∈ Finset.range (k+1), (1 + z i)) - 1) := by
  rw [Finset.prod_range_succ, ← div_div, mul_sub, mul_div_cancel₀ _ (h k)]
  ring

theorem product_data_error (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (hr : 1 < r) (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r))
    {α : E} (ha : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    (z : ℕ → E) (hn : ∀ k, 1 + z k ≠ 0)
    {T : ℝ} (hT : 0 ≤ T) (hh : ∀ k, logHeight₁ (z k) ≤ T * (u k : ℝ))
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ k, ‖(z k : ℂ)‖ ≤ B * ‖(α : ℂ)‖ ^ u k)
    (s : E) (hs : (s : ℂ) = ∏' i, (1 + (z i : ℂ))) :
    ∃ Y : ℕ → E, (∀ k, Y k = z k + (1 + z k) * Y (k+1)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (Y k) ≤ C * (u k : ℝ)) ∧
      Tendsto (fun k => (((Y k - z k) / α ^ u k : E) : ℂ)) atTop (𝓝 0) := by
  let Y := fun k => s / (∏ i ∈ Finset.range k, (1 + z i)) - 1
  have hrec : ∀ k, Y k = z k + (1 + z k) * Y (k+1) := product_recurrence s z hn
  refine ⟨Y, hrec, product_budget s z hT hh hp hr hl, ?_⟩
  obtain ⟨C,_,hC⟩ := product_geometric_tail hu (norm_nonneg _) ha1 hB (fun i => (z i : ℂ)) hbound
  have htail (k : ℕ) : ‖(Y k : ℂ)‖ ≤ C * ‖(α : ℂ)‖ ^ u k := by
    have he : (s : ℂ) = (∏ i ∈ Finset.range k, (1 + (z i : ℂ))) *
        ∏' i, (1 + (z (i+k) : ℂ)) := hs.trans
      (HasProd.prod_range_mul (f := fun i => 1 + (z i : ℂ)) (k := k) (hC k).1).tprod_eq
    have hn' : ∏ i ∈ Finset.range k, (1 + (z i : ℂ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ hi => hn i (Subtype.ext ?_)
      exact hi
    have hy : (Y k : ℂ) = (∏' i, (1 + (z (i+k) : ℂ))) - 1 := by
      change E.subtype (s / (∏ i ∈ Finset.range k, (1 + z i)) - 1) = _
      rw [map_sub, map_div₀, map_prod, map_one]
      simp only [map_add, map_one, Subfield.subtype_apply, he, mul_div_cancel_left₀ _ hn']
    rw [hy]
    exact (hC k).2
  simp only [Subfield.coe_div, Seam.val_pow, Subfield.coe_sub]
  refine product_scaled_error hu hp hr hl (fun h => ha (Subtype.ext h)) ha1 _ hB hbound
    (fun k => (Y k : ℂ)) ?_ htail
  intro k
  rw [hrec k, Subfield.coe_add, Subfield.coe_mul, Subfield.coe_add, Subfield.coe_one]

theorem product_data (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (hr : 1 < r) (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r))
    {α : E} (ha : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    (z : ℕ → E) (hn : ∀ k, 1 + z k ≠ 0)
    {T : ℝ} (hT : 0 ≤ T) (hh : ∀ k, logHeight₁ (z k) ≤ T * (u k : ℝ))
    {c : ℂ} (hz : Tendsto (fun k => ((z k / α ^ u k : E) : ℂ)) atTop (𝓝 c))
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ k, ‖(z k : ℂ)‖ ≤ B * ‖(α : ℂ)‖ ^ u k)
    (s : E) (hs : (s : ℂ) = ∏' i, (1 + (z i : ℂ))) :
    ∃ Y : ℕ → E, (∀ k, Y k = z k + (1 + z k) * Y (k+1)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (Y k) ≤ C * (u k : ℝ)) ∧
      Tendsto (fun k => ((Y k / α ^ u k : E) : ℂ)) atTop (𝓝 c) := by
  obtain ⟨Y,hrec,hbudget,he⟩ :=
    product_data_error hu hp hr hl ha ha1 z hn hT hh hB hbound s hs
  refine ⟨Y,hrec,hbudget,?_⟩
  have ht := he.add hz
  rw [zero_add] at ht
  refine ht.congr (fun k => ?_)
  rw [← Subfield.coe_add, ← add_div, sub_add_cancel]

end Star
