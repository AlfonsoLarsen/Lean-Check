module
public import AI.Realization
public import AI.All
public import AI.Pair

/-! Two closed instantiations for the floor sequence, with no hypotheses. -/
@[expose] public section
namespace SeamAI

theorem floor_all :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (moment (1/2 : ℂ) floorU) :=
  floor_control many_core

theorem floor_PQR :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      ![lacP (1/2) floorU, lacQ (1/2) floorU, lacR (1/2) floorU] :=
  normalized_of_all floor_all

end SeamAI
