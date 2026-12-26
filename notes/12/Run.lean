import PolySeam

/- Execution examples. Run with "lake env lean Run.lean" after the build.
The integer b^E is represented by printing b and E separately. -/
open PolySeam PolySeam.Effective

def identityCoeffs (_ : Unit) (j : ℕ) : ℚ := if j = 1 then 1 else 0

def report (c : Code) : IO Unit := do
  IO.println (repr c)
  IO.println s!"start = {c.start}"
  IO.println s!"K = {c.b} ^ {c.index}"

#eval report (effectiveCode 2 1 (fun _ : Unit => 1) identityCoeffs)
#eval report (effectiveCode 10 1 (fun _ : Unit => 1) identityCoeffs)
#eval report (SquareTriangle.code 10 2)
