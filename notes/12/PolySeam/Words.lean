module

public import PolySeam.Model

@[expose] public section

/-! # Words in a finite product of digit streams -/
noncomputable section
namespace PolySeam
open Filter Topology

variable {ι : Type} {b : ℕ} (S : ι → Stream b)

def weight (x : ι × ℤ) : ℝ := (S x.1).w x.2
def correction (x : ι × ℤ) : ℝ := (S x.1).m x.2
def realize (n : ℕ) (l : List (ι × ℤ)) : List (ι × ℕ) :=
  l.map (fun x => (x.1, widthAt (S x.1).d x.2 n))
def cost (l : List (ι × ℕ)) : ℕ :=
  (l.map (fun x => (S x.1).len x.2)).sum
def amplitude (l : List (ι × ℕ)) : ℝ :=
  (l.map (fun x => (S x.1).u x.2)).prod
def cut (H : ℕ) (i : ι) : ℝ :=
  ∑ h ∈ Finset.range (H+1), (S i).u h / (b:ℝ)^((S i).len h)
def target (l : List (ι × ℤ)) (n : ℕ) := cost S (realize S n l)

@[simp] theorem cost_cons (x : ι × ℕ) (l : List (ι × ℕ)) :
    cost S (x :: l) = (S x.1).len x.2 + cost S l := by simp [cost]

@[simp] theorem amp_cons (x : ι × ℕ) (l : List (ι × ℕ)) :
    amplitude S (x :: l) = (S x.1).u x.2 * amplitude S l := by simp [amplitude]

@[simp] theorem realize_fst (n : ℕ) (l : List (ι × ℤ)) :
    (realize S n l).map Prod.fst = l.map Prod.fst := by simp [realize, Function.comp_def]

theorem width_range (d : ℕ) (hd : 0 < d) (k : ℤ) :
    ∀ᶠ n in atTop, 0 < widthAt d k n ∧ widthAt d k n ≤ n^2 := by
  filter_upwards [eventually_gt_atTop (k.natAbs + d + 1)] with n hn
  have h₁ : n ≤ d*n := Nat.le_mul_of_pos_left n hd
  have h₂ := Nat.mul_le_mul_right n (show d+1 ≤ n by omega)
  rw [Nat.add_mul, one_mul] at h₂
  have hk : (- (k.natAbs : ℤ) ≤ k ∧ k ≤ k.natAbs) := by omega
  unfold widthAt
  rw [← Nat.cast_mul, sq]
  omega

theorem realize_range (l : List (ι × ℤ)) :
    ∀ᶠ n in atTop, ∀ x ∈ realize S n l, 0 < x.2 ∧ x.2 ≤ n^2 := by
  induction l with
  | nil => simp [realize]
  | cons x l ih =>
    filter_upwards [ih, width_range _ (S x.1).hd x.2] with n hn hk
    intro a ha
    change a ∈ (_, widthAt _ _ _) :: realize S n l at ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact hk
    · exact hn _ h

end PolySeam
end
