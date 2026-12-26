module

public import PolySeam.Base

@[expose] public section

noncomputable section
namespace PolySeam
open Filter Topology

def radixScale (b : ℕ) (n : ℕ) : ℝ := n * (b : ℝ)^n

def widthAt (d : ℕ) (k : ℤ) (n : ℕ) : ℕ := ((d:ℤ) * n + k).toNat

structure Growth (b : ℕ) where
  d : ℕ
  hd : 0 < d
  len : ℕ → ℕ
  mono : Monotone len
  w : ℤ → ℝ
  m : ℤ → ℝ
  pos : ∀ k, 0 < w k
  small : Tendsto w atBot (𝓝 0)
  large : Tendsto w atTop atTop
  small₂ : Tendsto m atBot (𝓝 0)
  asymp : ∀ k, Tendsto (fun n => ((len (widthAt d k n) : ℝ) - w k * radixScale b n) /
    (b : ℝ)^n) atTop (𝓝 (m k))

structure Stream (b : ℕ) extends Growth b where
  u : ℕ → ℝ
  x : ℝ
  lower : ∀ h, 0 < h → u h ≤ 1 / (b : ℝ) - 1
  bound : ∃ C : ℝ, 0 < C ∧ (∀ h, |u h| ≤ C) ∧
    ∀ H, |x - ∑ h ∈ Finset.range (H+1), u h / (b : ℝ)^(len h)| ≤ C / (b : ℝ)^(len H)
  den : ∃ c : ℕ, ∀ M : ℕ, ∃ D : ℕ, 0 < D ∧ D ≤ b^(c*(M+1)^2) ∧
    ∀ h ≤ M, ∃ z : ℤ, u h * D = (z : ℝ)

end PolySeam
end
