module
public import AI.MomentCoeff
public import AI.MomentData
public import AI.MomentTails
public import AI.Orbit

/-! Two weighted Lambert prefixes in one field of germs. -/

@[expose] public section
open Filter Topology Star Seam
namespace SeamAI
noncomputable section
variable {E : Subfield ℂ} {U : Ultrafilter ℕ} {u : ℕ → ℕ} {α : E}

def morb (U : Ultrafilter ℕ) (α : E) (u : ℕ → ℕ) (s t i : ℕ) (j : Fin 2) :
    H U E := Seam.mk U (fun k => momZ α u s t (k+i) j)

lemma morb_step (U : Ultrafilter ℕ) (α : E) (u : ℕ → ℕ) (s t i : ℕ) (j : Fin 2) :
    morb U α u s t (i+1) j = morb U α u s t i j +
      momentCoeff U E u s t i j * (atom U α u i / (1 - atom U α u i)) := by
  change Seam.mk U _ = Seam.mk U (fun k => momZ α u s t (k+i) j +
    (u (k+i) : E)^(![s,t] j) * (α ^ u (k+i) / (1 - α ^ u (k+i))))
  apply congrArg (Seam.mk U)
  funext k
  rw [← Nat.add_assoc]
  exact momZ_step α u s t (k+i) j

lemma morb_mem [NumberField E] (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (s t i : ℕ) (j : Fin 2) : morb U α u s t i j ∈ S g E := by
  have hl := (momZ_limit ha ha1 g.mono g.pos s t j).comp (tendsto_add_atTop_nat i)
  exact (mem_S g).mpr (slow_const g _
    ((hl.norm.eventually (ge_mem_nhds (lt_add_one _))).filter_mono g.up))

lemma morb_den_unit (g : Frame U u) (ha1 : ‖(α:ℂ)‖ < 1) (i : ℕ) :
    (1 - atom U α u i)⁻¹ ∈ S g E ∧ 1 - atom U α u i ≠ 0 := by
  have hlim : Tendsto (fun k => ((1 - α ^ u (k+i) : E) : ℂ)) atTop (𝓝 1) := by
    simpa only [Subfield.coe_sub, Subfield.coe_one, sub_zero] using
      (atom_lim α ha1 g.mono i).const_sub (1 : ℂ)
  exact (unit_lim g hlim one_ne_zero).2

end
end SeamAI
