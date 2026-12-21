module
public import Star.GridStable

@[expose] public section
namespace SeamAI
open Seam

/-- The field of sublinear-height coefficients in the chosen frame. -/
noncomputable def subK {U : Ultrafilter ℕ} {u : ℕ → ℕ} (g : Frame U u)
    (E : Subfield ℂ) [NumberField E] : Subfield (H U E) :=
  { R g E with inv_mem' := fun _ h => inv_R g h }

end SeamAI
