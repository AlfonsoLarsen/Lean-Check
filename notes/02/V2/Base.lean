module

public import V2.Plan
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The real ultrapower, its quotient map and the subexponential bound. -/

@[expose] public section

open Filter
namespace Kepler.Moving
noncomputable section

abbrev F : Filter ℕ := (hyperfilter ℕ : Filter ℕ)
abbrev H := Germ (hyperfilter ℕ : Filter ℕ) ℝ

def mk : (ℕ → ℝ) →+* H where
  toFun f := (f : Germ (hyperfilter ℕ : Filter ℕ) ℝ)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def eg (u : ℕ → ℕ) (a : ℝ) : H := mk (fun k => Real.exp (a * (u k : ℝ)))

def Slow (u : ℕ → ℕ) (x : H) : Prop := ∀ ε : ℝ, 0 < ε → |x| ≤ eg u ε

end
end Kepler.Moving
