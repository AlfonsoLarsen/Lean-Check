module
public import Mathlib

@[expose] public section


/-!
# Decimal isolation with bounded offsets

The list stores exponents, allowing repetitions and arbitrary order.
A single step of long division either removes a digit or shortens a
representation by nine terms for each carry.
-/

namespace DigitalSeam

/-- Evaluate a list of decimal exponents. -/
def weight (a : List ℕ) : ℕ := (a.map (fun j => (10 : ℕ)^j)).sum

private lemma weight_cons (i : ℕ) (a : List ℕ) :
    weight (i :: a) = 10^i + weight a := by
  simp [weight]

private lemma weight_pad (t : ℕ) (a : List ℕ) :
    weight (List.replicate t 0 ++ a) = t + weight a := by
  simp [weight]

private lemma split_zeros (a : List ℕ) :
    ∃ (t : ℕ) (c : List ℕ), a.Perm (List.replicate t 0 ++ c.map Nat.succ) ∧
      weight a = t + 10 * weight c := by
  induction a with
  | nil => exact ⟨0, [], .refl _, by simp [weight]⟩
  | cons j a ih =>
    obtain ⟨t, c, h, e⟩ := ih
    cases j with
    | zero =>
      refine ⟨t+1, c, ?_, ?_⟩
      · simpa only [List.replicate_succ, List.cons_append] using h.cons 0
      · rw [weight_cons, e, pow_zero]
        omega
    | succ j =>
      refine ⟨t, j :: c, ?_, ?_⟩
      · rw [List.map_cons]
        exact (h.cons j.succ).trans List.perm_middle.symm
      · rw [weight_cons, weight_cons, pow_succ, e]
        ring

private lemma divide (a : List ℕ) :
    ∃ b : List ℕ, weight b = weight a / 10 ∧
      b.length + weight a % 10 ≤ a.length ∧
      (b.length + weight a % 10 = a.length →
       a.Perm (List.replicate (weight a % 10) 0 ++ b.map Nat.succ)) := by
  obtain ⟨t, c, h, e⟩ := split_zeros a
  have hl : a.length = t + c.length := by simpa using h.length_eq
  let b := List.replicate (t/10) 0 ++ c
  have hw : weight b = t/10 + weight c := weight_pad _ _
  have hb : b.length = t/10 + c.length := by simp [b]
  refine ⟨b, by omega, by omega, ?_⟩
  intro he
  have ht : t/10 = 0 := by omega
  have hm : weight a % 10 = t := by omega
  simpa only [hm, b, ht, List.replicate_zero, List.nil_append] using h

/-- The decimal integer consisting of v ones followed by p zeros. -/
def row (p v : ℕ) : ℕ := ∑ r ∈ Finset.range v, (10:ℕ)^(p+r)

private lemma row_shift (p v : ℕ) : row (p+1) v = 10 * row p v := by
  unfold row
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show p+1+i = p+i+1 by omega, pow_succ, mul_comm]

private lemma row_head (v : ℕ) : row 0 (v+1) = 1 + 10 * row 0 v := by
  rw [← row_shift]
  unfold row
  rw [Finset.sum_range_succ', add_comm]
  simp [add_comm]

private lemma ones_unique (v : ℕ) (a : List ℕ) (hl : a.length ≤ v)
    (hw : weight a = row 0 v) : a.Perm (List.range v) := by
  induction v generalizing a with
  | zero =>
    have : a = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this]
  | succ v ih =>
    obtain ⟨b, e, h, hperm⟩ := divide a
    rw [row_head] at hw
    have hm : weight a % 10 = 1 := by omega
    have hb : b.Perm (List.range v) := ih b (by omega) (by omega)
    have hlen : b.length = v := by simpa using hb.length_eq
    have hp := hperm (by omega)
    rw [hm] at hp
    rw [List.range_succ_eq_map]
    exact hp.trans ((hb.map Nat.succ).cons 0)

private lemma shifted_unique (p v : ℕ) (a : List ℕ) (hl : a.length ≤ v)
    (hlow : row (p+1) v ≤ weight a + 10^p)
    (hhigh : weight a ≤ row (p+1) v + 10^p) :
    a.Perm ((List.range v).map (fun r => p+1+r)) := by
  induction p generalizing a with
  | zero =>
    rw [pow_zero, row_shift] at hlow hhigh
    obtain ⟨b, e, h, hperm⟩ := divide a
    have he : weight a = 10 * row 0 v := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with lt | gt
      · cases v with
        | zero => simp [row] at lt
        | succ v =>
          rw [row_head] at lt hlow hhigh
          obtain ⟨c, ec, hc, _⟩ := divide b
          have hp := ones_unique v c (by omega) (by omega)
          have hc' : c.length = v := by simpa using hp.length_eq
          omega
      · have hp := ones_unique v b (by omega) (by omega)
        have hb : b.length = v := by simpa using hp.length_eq
        omega
    have hp := ones_unique v b (by omega) (by omega)
    have hb : b.length = v := by simpa using hp.length_eq
    have hm : weight a % 10 = 0 := by omega
    have hp' := hperm (by omega)
    rw [hm, List.replicate_zero, List.nil_append] at hp'
    apply hp'.trans
    simpa only [Nat.succ_eq_add_one, add_comm 1] using hp.map Nat.succ
  | succ p ih =>
    rw [row_shift (p+1), pow_succ] at hlow hhigh
    obtain ⟨b, e, h, hperm⟩ := divide a
    have hp := ih b (by omega) (by omega) (by omega)
    have hb : b.length = v := by simpa using hp.length_eq
    have hm : weight a % 10 = 0 := by omega
    have hp' := hperm (by omega)
    rw [hm, List.replicate_zero, List.nil_append] at hp'
    apply hp'.trans
    have hpm := hp.map Nat.succ
    rw [List.map_map] at hpm
    have hfun : (Nat.succ ∘ (fun r => p + 1 + r)) = (fun r => p.succ + 1 + r) := by
      funext x
      simp only [Function.comp_apply]
      omega
    rw [hfun] at hpm
    exact hpm

private lemma row_as_list (p v : ℕ) :
    weight ((List.range v).map (fun r => p+r)) = row p v := by
  induction v with
  | zero => simp [row, weight]
  | succ v ih =>
    simp only [weight, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, row, Finset.sum_range_succ] at *
    rw [ih]

/-- Bounded decimal shifts cannot make the marked exponent collide with any
other sum of at most v powers. Repeated exponents are allowed in the competitor. -/
theorem decimal_isolation {D p v m s t : ℕ} (a : List ℕ)
    (hD : D < 10^p) (hm : 0 < m) (hs : s ≤ D) (ht : t ≤ D) (hl : a.length ≤ v)
    (he : s + m * (∑ r ∈ Finset.range v, (10 : ℕ)^(p+1+r)) =
      t + m * (a.map (fun j => (10 : ℕ)^j)).sum) :
    s = t ∧ a.length = v ∧ a.Perm ((List.range v).map (fun r => p+1+r)) := by
  change s + m * row (p+1) v = t + m * weight a at he
  have hmul := Nat.le_mul_of_pos_left (10^p) hm
  have hlower : row (p+1) v ≤ weight a + 10^p := by
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [Nat.mul_add]
    omega
  have hupper : weight a ≤ row (p+1) v + 10^p := by
    apply Nat.le_of_mul_le_mul_left _ hm
    rw [Nat.mul_add]
    omega
  have hp := shifted_unique p v a hl hlower hupper
  have hw : weight a = row (p+1) v := by
    rw [← row_as_list]
    exact (hp.map (fun j => (10 : ℕ)^j)).sum_eq
  rw [hw] at he
  exact ⟨by omega, by simpa using hp.length_eq, hp⟩

end DigitalSeam

#print axioms DigitalSeam.decimal_isolation
