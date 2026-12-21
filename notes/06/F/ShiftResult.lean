module

public import F.Main
public import F.Shift

/-! Perturbations of the exponents by o(d^k). No common rate of convergence
or independence among the perturbations is assumed. -/

@[expose] public section
open Filter Topology Height
namespace Fred

variable {ι : Type} {E : Subfield ℂ} [NumberField E] {α : E}
    {d : ι → ℕ} {u : ι → ℕ → ℕ} {s : ι → ℕ → E}

theorem shifted_weighted_independent (ha : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    (hd : ∀ i, 2 ≤ d i) (hi : Function.Injective d)
    (hu : ∀ i, Tendsto (fun k => (u i k : ℝ) / (d i : ℝ)^k) atTop (𝓝 1))
    (hs : ∀ i k, s i k ≠ 0)
    (hs' : ∀ i, Tendsto (fun k => logHeight₁ (s i k) / (d i : ℝ)^k) atTop (𝓝 0)) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i => ∑' k, (s i k : ℂ) * (α : ℂ) ^ (u i k)) := by
  choose c hc hc' he using fun i => shift_weighted ha (hd i) (hu i) (hs i) (hs' i)
  rw [← funext he]
  simpa only [value, Subfield.coe_mul, Seam.val_pow] using
    fredholm_independent ha ha1 hd hi hc hc'

theorem shifted_independent (ha : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    (hd : ∀ i, 2 ≤ d i) (hi : Function.Injective d)
    (hu : ∀ i, Tendsto (fun k => (u i k : ℝ) / (d i : ℝ)^k) atTop (𝓝 1)) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i => ∑' k, (α : ℂ) ^ (u i k)) := by
  choose c hc hc' he using fun i => shift_series ha (hd i) (hu i)
  rw [← funext he]
  simpa only [value, Subfield.coe_mul, Seam.val_pow] using
    fredholm_independent ha ha1 hd hi hc hc'

theorem shifted_weighted_measure [Fintype ι] (ha : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    (hd : ∀ i, 2 ≤ d i) (hi : Function.Injective d)
    (hu : ∀ i, Tendsto (fun k => (u i k : ℝ) / (d i : ℝ)^k) atTop (𝓝 1))
    (hs : ∀ i k, s i k ≠ 0)
    (hs' : ∀ i, Tendsto (fun k => logHeight₁ (s i k) / (d i : ℝ)^k) atTop (𝓝 0))
    (T : Finset (ι →₀ ℕ)) :
    measure E T (fun i => ∑' k, (s i k : ℂ) * (α : ℂ) ^ (u i k)) := by
  choose c hc hc' he using fun i => shift_weighted ha (hd i) (hu i) (hs i) (hs' i)
  rw [← funext he]
  exact fredholm_measure ha ha1 hd hi hc hc' T

#print axioms shifted_weighted_independent
#print axioms shifted_independent
#print axioms shifted_weighted_measure

end Fred
