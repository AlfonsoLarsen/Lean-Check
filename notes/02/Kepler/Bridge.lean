module

public import Kepler.Field
public import Kepler.NormBudget
public import Kepler.FirstOmitted
public import Kepler.Leading
public import Mathlib.Algebra.Order.Floor.Semifield

/-! The real series and its image inside the fixed subfield. -/

@[expose] public section

open Filter Topology
namespace Kepler.Fib

theorem idx_floor (k : ℕ) : ⌊(3 / 2 : ℝ) ^ (k+2)⌋₊ = idx k := by
  rw [div_pow, idx, ← Nat.floor_div_eq_div (K := ℝ)]
  norm_cast

theorem tailK_real {K : Subfield ℝ} (s w : K) (hs : (s : ℝ) = fibSum)
    (hw : (w : ℝ) = Real.sqrt 5) (k : ℕ) :
    ((tailK s w k : K) : ℝ) = Y k := by
  change K.subtype (tailK s w k) = Y k
  simp only [tailK, Y, fibTerm, map_div₀, map_sub, map_sum, map_one, map_natCast]
  rw [K.subtype_apply, K.subtype_apply, hs, hw]

/-- The proposed series converges as a genuine real series. -/
theorem summable_three_halves :
    Summable (fun k : ℕ => 1 / (Nat.fib ⌊(3 / 2 : ℝ) ^ (k+2)⌋₊ : ℝ)) := by
  simp only [idx_floor]
  exact fibTerm_summable

/-- The only analytic input still required by the field argument. -/
def WindowProperty : Prop :=
  ∀ (K : Subfield ℝ) (a : K), (a : ℝ) = t → ∀ L : ℕ,
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f : Polynomial K,
      Leads (fun n => t ^ step L (σ n))
        (fun n => Y (σ n) - ((f.eval (a ^ (2 * step L (σ n))) : K) : ℝ))
        (weight L (L+1))

end Kepler.Fib
