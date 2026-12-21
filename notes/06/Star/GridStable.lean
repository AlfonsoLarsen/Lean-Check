module
public import Star.GridUnit

/-! Principal units for the subring of subexponential growth. -/

@[expose] public section
open Seam Filter
namespace Star

variable {E : Subfield ℂ} {U : Ultrafilter ℕ} {u : ℕ → ℕ} {α : E}

/-- A uniform lower bound on the chosen absolute value suffices for inversion
in the growth subring. -/
lemma half_unit (g : Frame U u) {v : ℕ → E}
    (h : ∀ᶠ k in (U : Filter ℕ), (1:ℝ)/2 ≤ ‖(v k : ℂ)‖) :
    Seam.mk U v ≠ 0 ∧ (Seam.mk U v)⁻¹ ∈ S g E := by
  constructor
  · intro hz
    obtain ⟨k,hk,hzero⟩ := (h.and
      (mk_eq.mp (show Seam.mk U v = Seam.mk U (fun _ => (0:E)) from hz))).exists
    rw [hzero, Subfield.coe_zero, norm_zero] at hk
    norm_num at hk
  · change Seam.mk U (fun k => (v k)⁻¹) ∈ S g E
    apply (mem_S _).mpr
    apply slow_const g 2
    filter_upwards [h] with k hk
    rw [Subfield.coe_inv, norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by rwa [← one_div])

/-- The ultrafilter chooses one of two alternatives uniformly. -/
lemma growth_dichotomy (g : Frame U u) (y : H U E) :
    (y ≠ 0 ∧ y⁻¹ ∈ S g E) ∨ (1+y ≠ 0 ∧ (1+y)⁻¹ ∈ S g E) := by
  obtain ⟨v, rfl⟩ := rep y
  by_cases h : ∀ᶠ k in (U : Filter ℕ), (1:ℝ)/2 ≤ ‖(v k : ℂ)‖
  · exact .inl (half_unit g h)
  right
  apply half_unit g (v := fun k => 1 + v k)
  filter_upwards [Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp h)] with k hk
  rw [Subfield.coe_add, Subfield.coe_one]
  have hb := norm_sub_norm_le (1:ℂ) (-(v k:ℂ))
  rw [norm_one, norm_neg, sub_neg_eq_add] at hb
  linarith

lemma stable_scale (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    {d : ℕ} (hd : 0 < d) : Stable (S g E) (scale U α u d) := by
  intro v hv
  rcases growth_dichotomy g (scale U α u d * v) with ⟨h0, hi⟩ | h
  · exfalso
    apply scale_tiny g ha ha1 hd _ ((S g E).neg_mem ((S g E).mul_mem hv hi))
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ h0]
  exact h

end Star
