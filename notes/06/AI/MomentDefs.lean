module

public import AI.WeightsLinear
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

/-! Strict prefixes of the lacunary Lambert moments. -/
@[expose] public section
namespace SeamAI
noncomputable section

variable {E : Subfield ℂ}

def momPref (a : E) (u : ℕ → ℕ) (s : ℕ) (k : ℕ) : E :=
  ∑ i ∈ Finset.range k, (u i : E)^s * (a ^ u i / (1 - a ^ u i))

def momZ (a : E) (u : ℕ → ℕ) (s t k : ℕ) : Fin 2 → E :=
  ![momPref a u s k, momPref a u t k]

theorem momPref_step (a : E) (u : ℕ → ℕ) (s k : ℕ) :
    momPref a u s (k+1) = momPref a u s k + (u k : E)^s * (a ^ u k / (1-a ^ u k)) :=
  Finset.sum_range_succ _ _

theorem momZ_step (a : E) (u : ℕ → ℕ) (s t k : ℕ) (j : Fin 2) :
    momZ a u s t (k+1) j = momZ a u s t k j +
      (u k : E)^(![s,t] j) * (a ^ u k / (1-a ^ u k)) := by
  fin_cases j
  · exact momPref_step a u s k
  · exact momPref_step a u t k

end
end SeamAI
