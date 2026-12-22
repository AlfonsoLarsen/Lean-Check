module
public import Seams
public import Limits
public import Isolation

@[expose] public section

/-! # Indices for simultaneous expansions in finitely many powers

The colours are the actual positive integer powers. The earlier development
uses zero-based indices, so colour n refers to the sequence at n - 1.
-/

open Finset Filter Topology
noncomputable section
namespace PowerSeam

def mark (n N j : ℕ) := n*(N+j) + (if n=1 then 0 else 1)

def rowTarget (n N b : ℕ) := ∑ j : Fin b, Seam.len (n-1) (mark n N j.val)

def target (S : Finset ℕ) (N : ℕ) (t : ℕ → ℕ) := ∑ n : ↥S, rowTarget n.val N (t n.val)

abbrev Word (S : Finset ℕ) (c N : ℕ) (e : ℕ → ℕ) := ∀ n : ↥S, Fin (e n.val) → Fin (c*N+1)

def expo {S : Finset ℕ} {c N : ℕ} {e : ℕ → ℕ} (w : Word S c N e) :=
  ∑ n : ↥S, ∑ i : Fin (e n.val), Seam.len (n.val-1) (w n i).val

def degree (S : Finset ℕ) (e : ℕ → ℕ) := ∑ n : ↥S, e n.val

abbrev DataSet := ∀ m : ℕ, Data m

def coeff (P : DataSet) (n h : ℕ) : ℝ := ((P (n-1)).u h : ℝ)

def cut (P : DataSet) (n c N : ℕ) : ℝ :=
  ∑ h : Fin (c*N+1), coeff P n h.val / (10:ℝ)^Seam.len (n-1) h.val

def monoVal (S : Finset ℕ) (x : ℕ → ℝ) (e : ℕ → ℕ) := ∏ n : ↥S, (x n)^(e n.val)

def poly (S : Finset ℕ) (s : Finset (ℕ → ℕ)) (p : (ℕ → ℕ) → ℤ) (x : ℕ → ℝ) :=
  ∑ e ∈ s, (p e:ℝ)*monoVal S x e

def digits (n : ℕ) := Seam.concat (n-1)

def Supported (S : Finset ℕ) (s : Finset (ℕ → ℕ)) : Prop :=
  ∀ e ∈ s, ∀ n, n ∉ S → e n = 0

end PowerSeam
end
