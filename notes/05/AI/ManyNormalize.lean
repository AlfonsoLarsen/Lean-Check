module

public import AI.MomentNormalize

/-! Joint independence of the three normalized odd moments. -/

@[expose] public section
namespace SeamAI

theorem normalized_of_all {α : ℂ} {u : ℕ → ℕ}
    (h : AlgebraicIndependent (algebraicClosure ℚ ℂ) (moment α u)) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) ![lacP α u, lacQ α u, lacR α u] := by
  let f : Fin 3 → ℕ := ![1,3,5]
  have hf : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  convert affine_independent (h.comp f hf) ![-24,240,-504]
    (by intro i; fin_cases i <;> norm_num) using 1
  funext i
  fin_cases i <;> norm_num [Function.comp, f, lacP, lacQ, lacR] <;> ring

end SeamAI
