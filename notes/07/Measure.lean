module
public import Core

@[expose] public section

noncomputable section
open Finset
namespace Seam
def PolyBound (x y : ℝ) : Prop :=
  ∀ s : Finset (ℕ × ℕ), ∃ K : ℕ, ∀ (H : ℕ) (p : ℕ × ℕ → ℤ),
    (∀ r ∈ s, (p r).natAbs ≤ 10^H) → (∃ r ∈ s, p r ≠ 0) →
    1 / (10:ℝ)^(K * (H+1)) ≤ |∑ r ∈ s, (p r : ℝ) * (x ^ r.1 * y ^ r.2)|
end Seam
