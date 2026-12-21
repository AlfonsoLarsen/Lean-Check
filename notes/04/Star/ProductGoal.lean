module

public import Seam.Main

/-! Interface between the arithmetic window argument and product tails. -/

@[expose] public section
open Filter Topology
namespace Star

def ProductGoal : Prop :=
  ∀ {E : Subfield ℂ} [NumberField E] {a b : ℕ} (_ : b < a) (_ : 2 ≤ b)
    (_ : a.Coprime b) {u : ℕ → ℕ} (_ : StrictMono u) (_ : ∀ k, 0 < u k)
    (_ : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    {α : E} (_ : α ≠ 0) (_ : ‖(α:ℂ)‖ < 1) (Y : ℕ → E)
    (_ : ∀ k, Y k = α ^ u k + (1 + α ^ u k) * Y (k+1))
    (_ : ∃ C : ℝ, 0 < C ∧ ∀ k, Height.logHeight₁ (Y k) ≤ C * (u k : ℝ))
    (_ : Tendsto (fun k => ((Y k / α^(u k) : E) : ℂ)) atTop (𝓝 1)), False

end Star
