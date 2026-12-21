module
public import Mathlib
public import Blocks

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace Seam
open Digital.Blocks
def scale (N : ℕ) : ℕ := N * 10^N
def len (m h : ℕ) : ℕ := width (threshold 10 (m+1) (by omega)) h
def decimal (m : ℕ) : ℝ :=
  limUnder atTop (fun k : ℕ => (blockPrefix (fun n => (n:ℚ)^(m+1))
    (threshold 10 (m+1) (by omega)) 10 k : ℝ))
def atCut (u : ℕ → ℝ) (m N : ℕ) : ℝ :=
  ∑ h : Fin (4*N+1), u h.val / (10:ℝ)^len m h.val
def rowDen (N : ℕ) : ℕ := ∏ j ∈ range (4*N+2), (10^(j+1)-1 : ℕ)^3
def Small (f : ℕ → ℝ) : Prop :=
  ∀ M : ℕ, ∀ᶠ N : ℕ in atTop, |f N| ≤ 1 / (10:ℝ)^(M * scale N)
abbrev Ix (N : ℕ) := Fin (4*N+1)
def degree (p : ℕ × ℕ) := p.1 + p.2
def Before (p t : ℕ × ℕ) : Prop := Prod.Lex (· < ·) (· ≤ ·) (p.2,p.1) (t.2,t.1)
abbrev Word (N : ℕ) (p : ℕ × ℕ) := (Fin p.1 → Ix N) × (Fin p.2 → Ix N)
def expo {N : ℕ} {p : ℕ × ℕ} (w : Word N p) : ℕ :=
  (∑ i, len 0 (w.1 i).val) + (∑ i, len 1 (w.2 i).val)
def target (N : ℕ) (t : ℕ × ℕ) : ℕ :=
  (∑ i : Fin t.1, len 0 (N+i.val)) + (∑ i : Fin t.2, len 1 (2*(N+i.val)+1))
end Seam
