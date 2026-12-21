module
public import Mathlib
public import DecimalPair

@[expose] public section


/-!
# The decimal pair with arbitrary integer exponents

Scaling the real equality by a common power of ten clears every negative
exponent. No bound on the exponents is part of the final statement.
-/

namespace DigitalSeam

/-- Real weight for a list of integer exponents. -/
noncomputable def zweight (A : List ℤ) : ℝ := (A.map (fun j => (10 : ℝ)^j)).sum

/-- The consecutive target exponents p,...,p+v-1. -/
def marks (p : ℤ) (v : ℕ) : List ℤ := (List.range v).map (fun j : ℕ => p + (j : ℤ))

private def up (L : ℕ) (j : ℤ) : ℕ := ((L : ℤ) + j).toNat

private lemma common_shift (l : List ℤ) :
    ∃ L : ℕ, ∀ j ∈ l, 0 < (L : ℤ) + j := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons j l ih =>
    obtain ⟨L, h⟩ := ih
    refine ⟨L + (-j).toNat + 1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := h x hx
      omega

private lemma scaled (A : List ℤ) (L : ℕ) (h : ∀ j ∈ A, 0 < (L : ℤ) + j) :
    (weight (A.map (up L)) : ℝ) = (10 : ℝ)^L * zweight A := by
  induction A with
  | nil => simp [weight, zweight]
  | cons j A ih =>
    have hj : ((up L j) : ℤ) = (L : ℤ) + j :=
      Int.toNat_of_nonneg (le_of_lt (h j List.mem_cons_self))
    have hpow : (10 : ℝ)^(up L j) = (10 : ℝ)^L * (10 : ℝ)^j := by
      rw [← zpow_natCast, hj, zpow_add₀ (by norm_num), zpow_natCast]
    have htail := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    change ((10^(up L j) + weight (A.map (up L)) : ℕ) : ℝ) =
      (10 : ℝ)^L * ((10 : ℝ)^j + zweight A)
    push_cast
    rw [htail, hpow, mul_add]

private lemma scaled_marks (L : ℕ) (p : ℤ) (v : ℕ) (h : 0 < (L : ℤ) + p) :
    (row (up L p) v : ℝ) = (10 : ℝ)^L * zweight (marks p v) := by
  have hv : ∀ j ∈ marks p v, 0 < (L : ℤ) + j := by
    intro j hj
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
    omega
  rw [← scaled _ _ hv]
  have map_eq : ((marks p v).map (up L)) = (List.range v).map (fun j => up L p + j) := by
    unfold marks
    rw [List.map_map]
    apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply, up]
    omega
  rw [map_eq]
  congr 1
  clear hv map_eq
  induction v with
  | zero => simp [row, weight]
  | succ v ih =>
    simp only [weight, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, row, Finset.sum_range_succ] at *
    rw [ih]

private lemma down_perm (L : ℕ) (p : ℤ) (v : ℕ) (A : List ℤ)
    (ha : ∀ j ∈ A, 0 < (L : ℤ) + j) (hp : 0 < (L : ℤ) + p)
    (h : (A.map (up L)).Perm ((List.range v).map (fun j => up L p + j))) :
    A.Perm (marks p v) := by
  let down := fun j : ℕ => (j : ℤ) - L
  have hh := h.map down
  rw [List.map_map, List.map_map] at hh
  have hleft : A.map (down ∘ up L) = A := by
    conv => rhs; rw [← List.map_id' A]
    apply List.map_congr_left
    intro j hj
    have := ha j hj
    simp only [Function.comp_apply, down, up]
    omega
  have hright : (List.range v).map (down ∘ (fun j => up L p + j)) = marks p v := by
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, down, up]
    omega
  rw [hleft, hright] at hh
  exact hh

/-- The integer-exponent version of decimal_pair_isolation. -/
theorem signed_pair_isolation (A B E : List ℤ) (p : ℤ) (c a I J : ℕ)
    (hlex : Prod.Lex (· < ·) (· ≤ ·)
      (B.length + E.length + J, A.length + I) (c, a))
    (he : zweight A + 2 * zweight E + 2 * Real.sqrt 10 * zweight B =
      zweight (marks p a) + 2 * Real.sqrt 10 * zweight (marks p c)) :
    B.Perm (marks p c) ∧ A.Perm (marks p a) ∧ E = [] ∧ I = 0 ∧ J = 0 := by
  obtain ⟨L, hL⟩ := common_shift (p :: (A ++ B ++ E))
  have hp := hL p List.mem_cons_self
  have ha : ∀ j ∈ A, 0 < (L : ℤ) + j := fun j hj => hL _ (by simp [hj])
  have hb : ∀ j ∈ B, 0 < (L : ℤ) + j := fun j hj => hL _ (by simp [hj])
  have he' : ∀ j ∈ E, 0 < (L : ℤ) + j := fun j hj => hL _ (by simp [hj])
  have hU : 0 < up L p := by unfold up; omega
  have h := decimal_pair_isolation (A.map (up L)) (B.map (up L)) (E.map (up L))
    (up L p) c a I J hU (by simpa only [List.length_map] using hlex) (by
      rw [scaled A L ha, scaled E L he', scaled B L hb, scaled_marks L p a hp,
        scaled_marks L p c hp]
      linear_combination (10 : ℝ)^L * he)
  exact ⟨down_perm L p c B hb hp h.1, down_perm L p a A ha hp h.2.1,
    List.map_eq_nil_iff.mp h.2.2.1, h.2.2.2⟩

end DigitalSeam

#print axioms DigitalSeam.signed_pair_isolation
