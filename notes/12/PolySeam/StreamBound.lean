module
public import PolySeam.Force
public import PolySeam.Expansion

@[expose] public section
/-! # Finite arithmetic estimates for the isolated-group argument

Each estimate has a natural threshold.  All hypotheses about the group
and the length of the retained prefix refer to the single scale in use.
-/
namespace PolySeam
open Finset

variable {ι : Type} {b B D L n r : ℕ}

/-- Uniform stream data, with the same integer bounding the coefficients,
the geometric tail constant and the denominator exponent. -/
structure StreamBound (S : ι → Stream b) (B : ℕ) : Prop where
  pos : 1 ≤ B
  amp : ∀ i h, |(S i).u h| ≤ (B:ℝ)
  tail : ∀ i H, |(S i).x - cut S H i| ≤ (B:ℝ) / (b:ℝ) ^ (S i).len H
  den : ∀ i H, ∃ d : ℕ, 0 < d ∧ d ≤ b^(B*(H+1)^2) ∧
    ∀ h ≤ H, ∃ z:ℤ, (S i).u h * d = (z:ℝ)

/-- For margin `(n*b^n)/L`, a common threshold for the denominator,
the number of words with their amplitudes, and the error of truncation.
Here `r` counts the streams and `D` bounds the word lengths. -/
def forceThreshold (B D L r : ℕ) : ℕ :=
  max 16 (L * (1 + B + 2*D + 4*B*D + 4*B*r*D))

end PolySeam
