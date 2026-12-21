module
public import AI.MomentOrbit

/-! The vector of strict prefixes of any collection of Lambert moments. -/

@[expose] public section
open Star Seam
namespace SeamAI
noncomputable section
variable {ι : Type} {E : Subfield ℂ} {U : Ultrafilter ℕ} {u : ℕ → ℕ} {α : E}

def manyZ (U : Ultrafilter ℕ) (α : E) (u : ℕ → ℕ) (s : ι → ℕ) (j : ℕ) (i : ι) :
    H U E := Seam.mk U (fun k => momPref α u (s i) (k+j))

lemma many_step (U : Ultrafilter ℕ) (α : E) (u : ℕ → ℕ) (s : ι → ℕ) (j : ℕ) (i : ι) :
    manyZ U α u s (j+1) i = manyZ U α u s j i +
      momentCoeff U E u (s i) (s i) j 0 * (atom U α u j / (1 - atom U α u j)) :=
  morb_step U α u (s i) (s i) j 0

lemma many_mem [NumberField E] (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (s : ι → ℕ) (j : ℕ) (i : ι) : manyZ U α u s j i ∈ S g E :=
  morb_mem g ha ha1 (s i) (s i) j 0

end
end SeamAI
