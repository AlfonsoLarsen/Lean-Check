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

@[expose] public section
namespace RowAI

structure Ratio where
  p : ℕ
  q : ℕ
  hq : 1 < q
  hpq : q < p
  cop : Nat.Coprime q p

lemma Ratio.qpos (R : Ratio) : 0 < R.q := Nat.zero_lt_of_lt R.hq
lemma Ratio.ppos (R : Ratio) : 0 < R.p := R.qpos.trans R.hpq
lemma Ratio.gt (R : Ratio) : (1:ℝ) < (R.p : ℝ) / R.q := by
  have := R.qpos
  rw [lt_div_iff₀ (by positivity), one_mul]
  exact_mod_cast R.hpq

end RowAI
