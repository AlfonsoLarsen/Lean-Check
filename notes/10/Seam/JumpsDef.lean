module

public import V2.Offsets

@[expose] public section

namespace Seam

/-- Defecto de un paso para la razón racional a/b. -/
def defect (a b : ℕ) (u : ℕ → ℕ) (k : ℕ) : ℤ :=
  (b : ℤ) * (u (k + 1) : ℤ) - (a : ℤ) * (u k : ℤ)

end Seam
