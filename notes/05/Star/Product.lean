module

public import Star.ProductData

/-! Specialization of the window obstruction to infinite products. -/

@[expose] public section
open Filter Topology Height IntermediateField
namespace Star

private theorem product_field (α S : ℂ) (ha : IsAlgebraic ℚ α) (hs : IsAlgebraic ℚ S) :
    ∃ E : Subfield ℂ, NumberField E ∧ α ∈ E ∧ S ∈ E := by
  let F := IntermediateField.adjoin ℚ ({α,S} : Set ℂ)
  have : FiniteDimensional ℚ F := finiteDimensional_adjoin_pair ha.isIntegral hs.isIntegral
  have hF : NumberField F := {}
  exact ⟨F.toSubfield, hF, mem_adjoin_pair_left ℚ α S, mem_adjoin_pair_right ℚ α S⟩

private theorem product_ratio_nat {r : ℚ} (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r) :
    ∃ a b : ℕ, b < a ∧ 2 ≤ b ∧ a.Coprime b ∧ (r : ℝ) = (a : ℝ)/b := by
  have hd := r.den_pos
  have hb : 2 ≤ r.den := by
    by_contra h
    have he : r.den = 1 := by omega
    exact hn ⟨r.num, by simpa [he] using r.num_div_den⟩
  have hnum : 0 ≤ r.num := Rat.num_nonneg.mpr (zero_le_one.trans hr.le)
  have hq : (r.num.natAbs : ℚ) / r.den = r := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hnum, r.num_div_den]
  refine ⟨r.num.natAbs, r.den, ?_, hb, r.reduced, ?_⟩
  · rw [← hq, one_lt_div (Nat.cast_pos.mpr hd)] at hr
    exact_mod_cast hr
  · simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun q : ℚ => (q : ℝ)) hq.symm

/-- Analytic convergence is independent of the arithmetic argument. -/
theorem product_multipliable {α : ℂ} (ha1 : ‖α‖ < 1) {u : ℕ → ℕ} (hu : StrictMono u) :
    Multipliable (fun k => 1 + α ^ u k) := by
  apply multipliable_one_add_of_summable (f := fun k => α ^ u k)
  simpa only [norm_pow, Function.comp_def] using
    (summable_geometric_of_lt_one (norm_nonneg _) ha1).comp_injective hu.injective

theorem product_of_goal (goal : ProductGoal)
    (α : ℂ) (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∏' k, (1 + α ^ u k)) := by
  intro hsum
  let y := ∏' k, (1 + α ^ u k)
  obtain ⟨E,hE,haE,hyE⟩ := product_field α y ha hsum
  let _ : NumberField E := hE
  let x : E := ⟨α,haE⟩
  let s : E := ⟨y,hyE⟩
  have hx : x ≠ 0 := fun h => ha0 (congrArg (fun a : E => (a : ℂ)) h)
  have hx1 : ‖(x : ℂ)‖ < 1 := ha1
  have hne (k : ℕ) : 1 + x ^ u k ≠ 0 := by
    intro h
    have hneg : x ^ u k = -1 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
    have hsmall : ‖(↑(x ^ u k) : ℂ)‖ < 1 := by
      rw [Seam.val_pow, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hx1 (hp k).ne'
    simp [hneg] at hsmall
  have hheight (k : ℕ) : logHeight₁ (x ^ u k) ≤ logHeight₁ x * (u k : ℝ) := by
    rw [logHeight₁_pow, mul_comm]
  have hleading : Tendsto (fun k => ((x ^ u k / x ^ u k : E) : ℂ)) atTop (𝓝 1) := by
    simpa only [div_self (pow_ne_zero _ hx), Subfield.coe_one] using
      (tendsto_const_nhds (x := (1:ℂ)) (f := (atTop : Filter ℕ)))
  have hbound (k : ℕ) : ‖(↑(x ^ u k) : ℂ)‖ ≤ 1 * ‖(x : ℂ)‖ ^ u k := by
    rw [Seam.val_pow, norm_pow, one_mul]
  have hs : (s : ℂ) = ∏' k, (1 + (↑(x ^ u k) : ℂ)) := by
    simp only [Seam.val_pow]
    rfl
  obtain ⟨Y,hrec,hbudget,ht⟩ := product_data hu hp (by exact_mod_cast hr : (1:ℝ) < r)
    hl hx hx1 _ hne (zero_le_logHeight₁ _) hheight hleading zero_le_one hbound s hs
  obtain ⟨a,b,hab,hb,hc,hq⟩ := product_ratio_nat hr hn
  rw [hq] at hl
  exact goal hab hb hc hu hp hl hx hx1 Y hrec hbudget ht

end Star
