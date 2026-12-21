module

public import Mathlib

/-! Combinatorial condition for coefficient extraction in geometric power series. -/

@[expose] public section

namespace Fred

def cost {ι : Type} (d : ι → ℕ) (M : Multiset (ι × ℕ)) : ℕ :=
  (M.map (fun p => d p.1 ^ p.2)).sum

def weight {ι : Type} (d : ι → ℕ) (I : Multiset ι) : ℕ := (I.map d).sum

/-- Every prescribed list of bases, with repetitions, allows a choice of
powers giving a coefficient with a unique representation up to reordering.
The only competitors of equal length that matter have at least its weight. -/
def Pick {ι : Type} (d : ι → ℕ) : Prop :=
  ∀ (I : Multiset ι) (E t : ℕ), t ≤ E →
  ∃ M : Multiset (ι × ℕ), M.map Prod.fst = I ∧
    ∀ (Q : Multiset (ι × ℕ)) (e : ℕ), e ≤ E →
      (Q.card < I.card ∨ (Q.card = I.card ∧ weight d I ≤ weight d (Q.map Prod.fst))) →
      e + cost d Q = t + cost d M → e = t ∧ Q = M

end Fred
