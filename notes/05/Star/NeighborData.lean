module

public import Seam.Main

/-! Consecutive moving Binet factors. The interface isolates the grid argument. -/

@[expose] public section

open Filter Topology

namespace Star
noncomputable section

def nsign {E : Subfield ℂ} (α : E) (u : ℕ → ℕ) (σ : ℕ → E) (k : ℕ) : E :=
  α ^ u k / (1 - σ k * (α ^ u k)^2)

def NeighborGoal : Prop :=
  ∀ {E : Subfield ℂ} [NumberField E] {a b : ℕ} (_ : b < a) (_ : 2 ≤ b)
    (_ : a.Coprime b) {u : ℕ → ℕ} (_ : StrictMono u) (_ : ∀ k, 0 < u k)
    (_ : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    {α : E} (_ : α ≠ 0) (_ : ‖(α:ℂ)‖ < 1)
    (Y σ : ℕ → E) (_ : ∀ k, σ k = 1 ∨ σ k = -1)
    (_ : ∀ k, Y k = nsign α u σ k * nsign α u σ (k+1) + Y (k+1))
    (_ : ∃ C : ℝ, 0 < C ∧ ∀ k, Height.logHeight₁ (Y k) ≤ C * (u k : ℝ))
    (_ : Tendsto (fun k => ((Y k / α^(u k + u (k+1)) : E) : ℂ)) atTop (𝓝 1)),
    False

end
end Star
