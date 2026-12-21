module
public import Mathlib

@[expose] public section

noncomputable section
namespace Jose

def Bound {σ : Type} (x : σ → ℝ) : Prop :=
  ∀ F : Finset (σ →₀ ℕ), ∃ K : ℕ, ∀ H : ℕ, ∀ P : MvPolynomial σ ℤ,
    P.support ⊆ F → (∀ t, |(P.coeff t : ℝ)| ≤ (2:ℝ)^H) → P ≠ 0 →
    1 / (2:ℝ) ^ (K * (H+1)) ≤ |MvPolynomial.aeval x P|

end Jose
