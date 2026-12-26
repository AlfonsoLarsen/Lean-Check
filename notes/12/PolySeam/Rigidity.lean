module
public import PolySeam.Base

@[expose] public section


namespace PolySeam

/-- The first-coordinate sum requires the full length. Equality in both
coordinates determines the list up to permutation. -/
structure Rigid {ι : Type} (w m : ι × ℤ → ℝ) (t : List (ι × ℤ)) : Prop where
  full : ∀ v : List (ι × ℤ), v.length ≤ t.length →
    (v.map w).sum = (t.map w).sum → v.length = t.length
  unique : ∀ v : List (ι × ℤ), v.length ≤ t.length →
    (v.map w).sum = (t.map w).sum → (v.map m).sum = (t.map m).sum → v.Perm t
end PolySeam
