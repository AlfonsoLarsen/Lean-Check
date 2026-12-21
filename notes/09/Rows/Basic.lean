module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section
namespace RowAI
noncomputable section

def rowMask {K : Type} [Field K] (α : K) (i : ℕ) (x : K) : K :=
  (1 - (x / α) ^ i) * (1 - (α * x) ^ i) / (1 - x ^ i) ^ 2

def rowPref {K : Type} [Field K] (α : K) (u : ℕ → ℕ) (i k : ℕ) : K :=
  ∏ l ∈ Finset.range k, rowMask α i (α ^ u l)

def rowValue (α : ℂ) (u : ℕ → ℕ) (i : ℕ) : ℂ :=
  ∏' k, rowMask α i (α ^ u k)

end
end RowAI
