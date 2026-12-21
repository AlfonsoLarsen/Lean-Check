module

public import Kepler.Contradiction
public import Kepler.Window

/-! # Transcendence at the indices floor((3/2)^(k+2)). -/

@[expose] public section

namespace Kepler.Fib

/-- Freeze the offsets in one finite window and use a polynomial, with an
error whose first nonzero term has odd order in the base parameter. -/
theorem window_property : WindowProperty := by
  intro K a ha L
  obtain ⟨σ,hσ,hf⟩ := exists_frozen_window L
  exact ⟨σ,hσ,windowPoly a L (σ 0),t ^ offset L (σ 0) (L+1),
    (pow_pos t_pos _).ne',window_error ha hσ hf⟩

/-- Fibonacci reciprocals on the rounded geometric progression, starting at k = 2. -/
theorem fibonacci_three_halves :
    Transcendental ℚ (∑' k : ℕ, 1 / (Nat.fib ⌊(3 / 2 : ℝ) ^ (k+2)⌋₊ : ℝ)) := by
  simp only [idx_floor]
  exact transcendental_of_window window_property

end Kepler.Fib
