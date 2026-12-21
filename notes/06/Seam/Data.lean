module

public import Seam.Slow

@[expose] public section
open Filter Topology Height
namespace Seam
noncomputable section
def box (J d : ℕ) := Finset.range J ×ˢ Finset.range d
def wt (a b J : ℕ) (p : ℕ × ℕ) := p.2 * (a ^ p.1 * b ^ (J - p.1))
variable {E : Subfield ℂ}
def part (s : E) (z : ℕ → E) (k : ℕ) := s - ∑ i ∈ Finset.range k, z i
def summand (α : E) (u : ℕ → ℕ) (c : ℕ → ℕ → E) (p : ℕ × ℕ) (k : ℕ) :=
  c (k+p.1) p.2 * α ^ (p.2 * u (k+p.1))

def Witness (a b : ℕ) (α : E) (u : ℕ → ℕ) (c : ℕ → ℕ → E) : Prop :=
  ∀ D : ℕ, 0 < D → ∃ L J d W : ℕ, L < J ∧
    b^(J-L) * (D^2 * b^L) < a^(L+1)*b^(J-(L+1)) ∧
    ¬ b^(J-L) ∣ W ∧ W < a^J ∧ W < d*b^J ∧
    ∃ᶠ k in atTop, ∑ p ∈ (box J d).filter (fun p => wt a b J p = W),
      summand α u c p k ≠ 0

structure Bounds [NumberField E] (α s : E) (u : ℕ → ℕ) (z : ℕ → E)
    (c : ℕ → ℕ → E) : Prop where
  coeff : ∀ i, (Set.range fun k => c k i).Finite
  height : ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (part s z k) ≤ C * (u k : ℝ)
  series : ∃ C : ℝ, ∀ k, ‖(part s z k : ℂ)‖ ≤ C * ‖(α : ℂ)‖ ^ u k
  taylor : ∀ d : ℕ, ∃ C : ℝ, ∀ᶠ k in atTop,
    ‖((z k - ∑ i ∈ Finset.range d, c k i * α^(i*u k) : E) : ℂ)‖ ≤
      C * ‖(α:ℂ)‖^(d*u k)

def Core : Prop :=
  ∀ {E : Subfield ℂ} [NumberField E] {a b : ℕ} (_ : b < a) (_ : 2 ≤ b)
    (_ : a.Coprime b) {u : ℕ → ℕ} (_ : StrictMono u) (_ : ∀ k, 0 < u k)
    (_ : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    {α : E} (_ : α ≠ 0) (_ : ‖(α:ℂ)‖ < 1)
    (s : E) (z : ℕ → E) (c : ℕ → ℕ → E),
    Bounds α s u z c → Witness a b α u c → False

end
end Seam
