module

public import AI.Signs

/-! Data obtained from a putative algebraic dependence of the two limits. -/

@[expose] public section
open Filter Topology MvPolynomial
namespace SeamAI

structure Input (E : Subfield ℂ) [NumberField E] (α : E) (u : ℕ → ℕ)
    (σ : ℕ → E) (a b : ℕ) (F : MvPolynomial (Fin 2) ℚ) : Prop where
  ha : α ≠ 0
  ha1 : ‖(α:ℂ)‖ < 1
  hu : StrictMono u
  hp : ∀ k, 0 < u k
  hs : ∀ k, σ k = 1 ∨ σ k = -1
  hab : b < a
  hb : 2 ≤ b
  hc : a.Coprime b
  hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b))
  hF0 : F ≠ 0
  hF : aeval (signsUV (α:ℂ) u (fun k => (σ k:ℂ))) F = 0
  hder : ∀ i : Fin 2, aeval (signsUV (α:ℂ) u (fun k => (σ k:ℂ))) (pderiv i F) ≠ 0

/-- The part of the argument taking place over a fixed number field. -/
def SignsCore : Prop := ∀ (E : Subfield ℂ) [NumberField E] (α : E) (u : ℕ → ℕ)
    (σ : ℕ → E) (a b : ℕ) (F : MvPolynomial (Fin 2) ℚ), Input E α u σ a b F → False

end SeamAI
