module
public import Star.Window
public import Star.GridUnit
/-! Arbitrary anchor sequences, including periodic profiles. -/
@[expose] public section
open Seam Filter Topology Kepler.Moving Height
namespace Star
noncomputable section

/-- In each required window, all earlier coordinates are on the grid.
The fresh one has unbounded weight relative to the anchor. -/
def Fresh (u N : ℕ → ℕ) : Prop :=
  ∀ D : ℕ, 0 < D → ∃ (q t J : ℕ) (w : ℕ → ℕ), 0 < q ∧ 0 < t ∧
    t * (D^2*q) < w J ∧ ¬ t ∣ w J ∧ (∀ j < J, t ∣ w j) ∧
    ∀ j ≤ J, Tendsto (fun k => (u (N k+j) : ℝ) / u (N k))
      atTop (𝓝 ((w j:ℝ)/(↑(t*q : ℕ):ℝ)))

def PowersProfileGoal : Prop :=
  ∀ {E : Subfield ℂ} [NumberField E] {u N : ℕ → ℕ} (_ : StrictMono u)
    (_ : ∀ k, 0 < u k) (_ : StrictMono N) (_ : Fresh u N)
    {α : E} (_ : α ≠ 0) (_ : ‖(α:ℂ)‖ < 1)
    (Y : ℕ → E) (_ : ∀ k, Y k = α ^ u k + Y (k+1))
    (_ : ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (Y k) ≤ C * (u k : ℝ))
    (_ : Tendsto (fun k => ((Y k / α^(u k) : E) : ℂ)) atTop (𝓝 1)), False

end
end Star
