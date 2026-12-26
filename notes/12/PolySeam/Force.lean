module
public import PolySeam.GapBound

@[expose] public section

/-! # Forcing an isolated group to vanish

At both ends of the group the denominator bound forces the preceding
partial sum to vanish. Subtracting these equalities gives the entire group.
-/

namespace PolySeam
open Finset

variable {α : Type}

private theorem force_prefix_zero {b D R Z g : ℕ} (hb : 1 < b) (hD : 0 < D)
    (hdB : D ≤ b ^ g) (hg : 1 ≤ g) (hR : R ≤ Z)
    (s t : Finset α) (p : α → ℝ) (L : α → ℕ) (hsub : t ⊆ s)
    (hd : ∀ i ∈ s, ∃ z : ℤ, p i * D = (z : ℝ))
    (hsize : ∑ i ∈ s, |p i| ≤ (b : ℝ) ^ (2 * g))
    (hearly : ∀ i ∈ t, L i + 8 * g ≤ R)
    (hlate : ∀ i ∈ s, i ∉ t → R ≤ L i)
    (hsmall : |(b : ℝ) ^ Z * (∑ i ∈ s, p i / (b : ℝ) ^ L i)| ≤ (b : ℝ) ^ (2 * g)) :
    ∑ i ∈ t, p i / (b : ℝ) ^ L i = 0 := by
  classical
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb0 := zero_lt_one.trans hb1
  let f := fun i => (b : ℝ) ^ R * (p i / (b : ℝ) ^ L i)
  have hall : |∑ i ∈ s, f i| ≤ (b : ℝ) ^ (2 * g) := by
    unfold f
    rw [← mul_sum, abs_mul, abs_of_pos (pow_pos hb0 _)]
    rw [abs_mul, abs_of_pos (pow_pos hb0 _)] at hsmall
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb1.le hR) (abs_nonneg _)).trans hsmall
  have htail : |∑ i ∈ s \ t, f i| ≤ (b : ℝ) ^ (2 * g) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (b := ∑ i ∈ s \ t, |p i|) (sum_le_sum ?_) ?_
    · intro i hi
      have hL := hlate i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
      unfold f
      rw [abs_mul, abs_div, abs_of_pos (pow_pos hb0 _), abs_of_pos (pow_pos hb0 _),
        ← mul_div_assoc, div_le_iff₀ (pow_pos hb0 _), mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1.le hL) (abs_nonneg _)
    · exact (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => abs_nonneg _)).trans hsize
  have hpre : |∑ i ∈ t, f i| ≤ 2 * (b : ℝ) ^ (2 * g) := by
    have he : (∑ i ∈ t, f i) = (∑ i ∈ s, f i) - ∑ i ∈ s \ t, f i := by
      rw [sum_sdiff_eq_sub hsub, sub_sub_cancel]
    rw [he, two_mul]
    exact (abs_sub _ _).trans (add_le_add hall htail)
  rcases early_dichotomy hb hD t p L (fun i hi => hd i (hsub hi)) hearly with hz | hge
  · rw [← mul_sum] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_pos hb0 _).ne'
  · have htwo : (2 : ℝ) ≤ (b : ℝ) ^ g := by
      have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
      exact hb2.trans (by simpa only [pow_one] using pow_le_pow_right₀ hb1.le hg)
    have hD' : (D : ℝ) ≤ (b : ℝ) ^ g := by exact_mod_cast hdB
    have hlt : |∑ i ∈ t, f i| * (D : ℝ) < (b : ℝ) ^ (8 * g) := by
      calc
        _ ≤ (b : ℝ) ^ g * (b : ℝ) ^ (2 * g) * (b : ℝ) ^ g := by
          apply mul_le_mul _ hD' (Nat.cast_nonneg _) (by positivity)
          exact hpre.trans (mul_le_mul_of_nonneg_right htwo (by positivity))
        _ = (b : ℝ) ^ (g + 2 * g + g) := by rw [pow_add, pow_add]
        _ < _ := pow_lt_pow_right₀ hb1 (by omega)
    exact False.elim (hlt.not_ge hge)

/-- A sufficiently small total sum annihilates the entire isolated middle
group. The group may have arbitrary signs and need not be a singleton. -/
theorem force_zero {b D T g : ℕ} (hb : 1 < b) (hD : 0 < D)
    (hdB : D ≤ b ^ g) (hg : 1 ≤ g) (s m : Finset α) (p : α → ℝ) (L : α → ℕ)
    (hsub : m ⊆ s) (hd : ∀ i ∈ s, ∃ z : ℤ, p i * D = (z : ℝ))
    (hsize : ∑ i ∈ s, |p i| ≤ (b : ℝ) ^ (2 * g))
    (hmid : ∀ i ∈ m, T ≤ L i ∧ L i ≤ T + 2 * g)
    (hsep : ∀ i ∈ s, i ∉ m → L i + 8 * g ≤ T ∨ T + 10 * g ≤ L i)
    (hsmall : |(b : ℝ) ^ (T + 10 * g) * (∑ i ∈ s, p i / (b : ℝ) ^ L i)| ≤
      (b : ℝ) ^ (2 * g)) :
    ∑ i ∈ m, p i / (b : ℝ) ^ L i = 0 := by
  classical
  let u := s.filter fun i => L i + 8 * g ≤ T
  have hu : u ⊆ s := filter_subset _ _
  have he (i) (hi : i ∈ u) : L i + 8 * g ≤ T := (mem_filter.mp hi).2
  have hl (i) (hi : i ∈ s) (hni : i ∉ u) (hnm : i ∉ m) : T + 10 * g ≤ L i :=
    (hsep i hi hnm).resolve_left (fun h => hni (mem_filter.mpr ⟨hi, h⟩))
  have hp : ∑ i ∈ u ∪ m, p i / (b : ℝ) ^ L i = 0 := by
    refine force_prefix_zero hb hD hdB hg le_rfl s (u ∪ m) p L
      (union_subset hu hsub) hd hsize ?_ ?_ hsmall
    · intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact (he i hi).trans (Nat.le_add_right _ _)
      · have := (hmid i hi).2
        omega
    · intro i hi hn
      exact hl i hi (fun hx => hn (mem_union_left _ hx)) (fun hx => hn (mem_union_right _ hx))
  have hz : ∑ i ∈ u, p i / (b : ℝ) ^ L i = 0 := by
    refine force_prefix_zero hb hD hdB hg (Nat.le_add_right T (10 * g)) s u p L hu
      hd hsize he ?_ hsmall
    intro i hi hn
    by_cases hm : i ∈ m
    · exact (hmid i hm).1
    exact (Nat.le_add_right _ _).trans (hl i hi hn hm)
  have hdisj : Disjoint u m := by
    refine disjoint_left.mpr fun i hi him => ?_
    have := he i hi
    have := (hmid i him).1
    omega
  rw [sum_union hdisj, hz, zero_add] at hp
  exact hp

end PolySeam

#print axioms PolySeam.force_zero
