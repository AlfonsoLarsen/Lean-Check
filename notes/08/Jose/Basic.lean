module
public import Mathlib

@[expose] public section

noncomputable section
open Filter Topology
namespace Jose

def Rich {ι : Type} (a : ι → ℕ → ℕ) : Prop :=
  ∀ (i : ι) (M : ℕ), ∃ K : ℕ, ∀ᶠ N : ℕ in atTop, ∃ s : Finset ℕ,
    M ≤ s.card ∧ ∀ k ∈ s, N ≤ a i k ∧ a i k ≤ K * N ∧
      ∀ v : ι × ℕ, v ≠ (i,k) → N ≤ Nat.dist (a i k) (a v.1 v.2)

def Sparse {ι : Type} (a : ι → ℕ → ℕ) : Prop :=
  ∀ K : ℕ, ∃ M : ℕ, ∀ᶠ N : ℕ in atTop, ∃ s : Finset (ι × ℕ),
    s.card ≤ M ∧ ∀ v : ι × ℕ, N ≤ a v.1 v.2 → a v.1 v.2 ≤ K * N → v ∈ s

def wt {ι : Type} (a : ι → ℕ → ℕ) (w : Multiset (ι × ℕ)) : ℕ :=
  (w.map (fun v => a v.1 v.2)).sum

def Protected {ι : Type} (a : ι → ℕ → ℕ) (N : ℕ) (w : Multiset (ι × ℕ)) : Prop :=
  ∀ v : Multiset (ι × ℕ), v.card ≤ w.card → v ≠ w → N ≤ Nat.dist (wt a w) (wt a v)

end Jose
