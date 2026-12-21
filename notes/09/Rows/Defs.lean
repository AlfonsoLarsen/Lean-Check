module
public import Rows.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section
namespace RowAI
open Polynomial
noncomputable section
variable {ι K : Type} [Fintype ι] [Field K]

def tick (M j : ℕ) : ℕ := 3^j * 2^(M-j)

def logWeight (K : Type) [Field K] (s : ι → ℕ) (ν μ : ι →₀ ℕ) (m : ℕ) : K :=
  ∑ i, if s i ∣ m then ((ν i : K) - (μ i : K)) * (s i : K) else 0

def logSum (α : K) (s : ι → ℕ) (ν μ : ι →₀ ℕ) (M : ℕ) (c : ℕ → K) (w : ℕ) : K :=
  ∑ j ∈ Finset.range M, if tick M j ∣ w then
    let m := w / tick M j
    (tick M j : K) * logWeight K s ν μ m * (α^m + (α^m)⁻¹ - 2) * c j ^ m
  else 0

def linPoly (a : K) (t : ℕ) : K[X] := 1 - C a * X^t

def rowNum (α : K) (s : ι → ℕ) (ν : ι →₀ ℕ) (M : ℕ) (c : ℕ → K) : K[X] :=
  ∏ j ∈ Finset.range M, ∏ i,
    (linPoly ((c j / α) ^ s i) (s i * tick M j) *
     linPoly ((α * c j) ^ s i) (s i * tick M j)) ^ ν i

def rowDen (s : ι → ℕ) (ν : ι →₀ ℕ) (M : ℕ) (c : ℕ → K) : K[X] :=
  ∏ j ∈ Finset.range M, ∏ i, (linPoly ((c j) ^ s i) (s i * tick M j) ^ 2) ^ ν i
end
end RowAI
