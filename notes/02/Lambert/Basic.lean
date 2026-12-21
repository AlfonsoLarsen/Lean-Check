module

public import V2.Main

/-! Base, término y cola de Lambert. -/

@[expose] public section

open Filter Topology Kepler.Moving
namespace Kepler.Lambert
noncomputable section

def t (B : ℕ) : ℝ := (B : ℝ)⁻¹

theorem t_pos {B : ℕ} (hB : 2 ≤ B) : 0 < t B :=
  inv_pos.mpr (Nat.cast_pos.mpr (by omega))

theorem t_lt_one {B : ℕ} (hB : 2 ≤ B) : t B < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < B by omega))

def term (B : ℕ) (u : ℕ → ℕ) (k : ℕ) : ℝ := 1 / ((B : ℝ) ^ u k - 1)

def cola {E : Type} [Field E] (B : ℕ) (u : ℕ → ℕ) (s : E) (k : ℕ) : E :=
  s - ∑ i ∈ Finset.range k, 1 / ((B : E) ^ u i - 1)

def tail (B : ℕ) (u : ℕ → ℕ) (k : ℕ) : ℝ :=
  cola B u (∑' i, 1 / ((B : ℝ) ^ u i - 1)) k

end
end Kepler.Lambert
