module
public import Star.MasksClass
public import Star.MasksPeriodic
public import Star.ProductExample
public import Star.NestedFrequent
public import Star.NestedQuotient
public import Star.NeighborCore
public import Star.Certificate
public import Star.Quotient
public import Star.MobiusBudget
public import Star.Periodic

/-! Unconditional statements of the requested controls. -/
@[expose] public section
open Filter Topology Seam
namespace Star

theorem product_three_halves :
    Transcendental ℚ (∏' k : ℕ, (1 + (1/2 : ℝ) ^ ⌊(3/2 : ℝ)^k⌋₊)) :=
  product_floor_of_goal product_core

theorem product_three_halves_from_two :
    Transcendental ℚ (∏' k : ℕ, (1 + (1/2 : ℝ) ^ ⌊(3/2 : ℝ)^(k+2)⌋₊)) :=
  product_floor_tail_of_goal product_core

theorem product_plus
    (α : ℂ) (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∏' k, (1 + α ^ u k)) :=
  product_of_goal product_core α ha ha0 ha1 u hu hp r hr hn hl

theorem fibonacci_neighbors
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / ((Nat.fib (u k) : ℝ) * Nat.fib (u (k+1)))) :=
  neighbor_fibonacci neighbor_core u hmono hu r hr hn hlim

theorem pell_neighbors
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / ((pell (u k) : ℝ) * pell (u (k+1)))) :=
  neighbor_pell neighbor_core u hmono hu r hr hn hlim

theorem lucas_neighbors
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / ((lucas (u k) : ℝ) * lucas (u (k+1)))) :=
  neighbor_lucas neighbor_core u hmono hu r hr hn hlim

end Star
