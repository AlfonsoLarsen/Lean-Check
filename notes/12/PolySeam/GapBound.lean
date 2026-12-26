module
public import PolySeam.Base

@[expose] public section
/-! # Rational lower bound from a two-sided gap around a single exponent -/
namespace PolySeam
open Finset
variable {α : Type}

theorem early_dichotomy {b D T g : ℕ} (hb : 1 < b) (hD : 0 < D)
    (s : Finset α) (p : α → ℝ) (L : α → ℕ)
    (hd : ∀ i ∈ s, ∃ z : ℤ, p i * D = (z : ℝ))
    (he : ∀ i ∈ s, L i + g ≤ T) :
    (∑ i ∈ s, (b:ℝ)^T * (p i / (b:ℝ)^L i)) = 0 ∨
      (b:ℝ)^g ≤ |∑ i ∈ s, (b:ℝ)^T * (p i / (b:ℝ)^L i)| * D := by
  classical
  have hb0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  choose! z hz using hd
  let Z := ∑ i ∈ s, z i * (b:ℤ)^(T - (L i + g))
  have hc : (∑ i ∈ s, (b:ℝ)^T * (p i / (b:ℝ)^L i)) * D = (Z : ℝ) * b^g := by
    unfold Z
    rw [sum_mul, Int.cast_sum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← hz i hi]
    have hpow : (b:ℝ)^T = (b:ℝ)^(T - (L i + g)) * ((b:ℝ)^L i * (b:ℝ)^g) := by
      rw [← pow_add, ← pow_add, Nat.sub_add_cancel (he i hi)]
    rw [hpow]
    field_simp
  by_cases h : Z = 0
  · left
    rw [h,Int.cast_zero,zero_mul] at hc
    exact (mul_eq_zero.mp hc).resolve_right (by positivity)
  · right
    have hZ : (1:ℝ) ≤ |(Z:ℝ)| := by exact_mod_cast Int.one_le_abs h
    have ha := congrArg abs hc
    simp only [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ D by positivity), abs_of_pos (pow_pos hb0 g)] at ha
    rw [ha]
    exact le_mul_of_one_le_left (by positivity) hZ

private theorem bounded_sum (s : Finset α) (f : α → ℝ) {Y : ℝ}
    (hy : ∀ i ∈ s, |f i| ≤ Y) :
    |∑ i ∈ s, f i| ≤ (s.card : ℝ) * Y :=
  (abs_sum_le_sum_abs f s).trans (by simpa using sum_le_card_nsmul s (fun i => |f i|) Y hy)

/-- All indices with cost T have the same, nonzero coefficient r. The
remaining terms are at distance at least g on either side. -/
theorem finite_gap {b D T g : ℕ} (hb : 1 < b) (hD : 0 < D)
    (s : Finset α) (p : α → ℝ) (L : α → ℕ) {C r δ : ℝ}
    (hC : 0 ≤ C) (hr : δ ≤ |r|)
    (hd : ∀ i ∈ s, ∃ z : ℤ, p i * D = (z:ℝ))
    (hsize : ∀ i ∈ s, |p i| ≤ C) (hw : ∃ i ∈ s, L i = T)
    (heq : ∀ i ∈ s, L i = T → p i = r)
    (hsep : ∀ i ∈ s, L i ≠ T → L i + g ≤ T ∨ T + g ≤ L i)
    (hleft : ((s.card:ℝ) * C + δ) * D < (b:ℝ)^g)
    (hright : (s.card:ℝ) * C / (b:ℝ)^g ≤ δ / 2) :
    δ / 2 ≤ |(b:ℝ)^T * (∑ i ∈ s, p i / (b:ℝ)^L i)| := by
  classical
  have hb0 : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb.le
  let u := s.filter (fun i => L i < T)
  let v := s.filter (fun i => ¬ L i < T)
  let m := v.filter (fun i => L i = T)
  let t := v.filter (fun i => ¬ L i = T)
  let f (i : α) := (b:ℝ)^T * (p i / (b:ℝ)^L i)
  have hsplit : (b:ℝ)^T * (∑ i ∈ s, p i / (b:ℝ)^L i) =
      (∑ i ∈ u, f i) + (∑ i ∈ m, f i) + ∑ i ∈ t, f i := by
    rw [add_assoc, show (∑ i ∈ m, f i) + ∑ i ∈ t, f i = ∑ i ∈ v, f i from
      sum_filter_add_sum_filter_not v _ f, show (∑ i ∈ u, f i) + ∑ i ∈ v, f i = ∑ i ∈ s, f i
      from sum_filter_add_sum_filter_not s _ f, mul_sum]
  have hmid : (∑ i ∈ m, f i) = (m.card : ℝ) * r := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_filter.mp hi
    have hi'' := (mem_filter.mp hi'.1).1
    unfold f
    rw [heq i hi'' hi'.2,hi'.2]
    field_simp
  obtain ⟨a,ha,he⟩ := hw
  have hm : (1:ℝ) ≤ m.card := by
    have : 1 ≤ m.card := one_le_card.mpr ⟨a, mem_filter.mpr
      ⟨mem_filter.mpr ⟨ha, by simp [he]⟩,he⟩⟩
    exact_mod_cast this
  have hm' : (m.card:ℝ) ≤ s.card := by
    exact_mod_cast (card_filter_le v (fun i => L i = T)).trans (card_filter_le s _)
  have ht' : (t.card:ℝ) ≤ s.card := by
    exact_mod_cast (card_filter_le v (fun i => ¬L i = T)).trans (card_filter_le s _)
  have htail : |∑ i ∈ t, f i| ≤ δ / 2 := by
    refine (bounded_sum t f (Y := C / (b:ℝ)^g) ?_).trans ?_
    · intro i hi
      have hi' := mem_filter.mp hi
      have hi'' := mem_filter.mp hi'.1
      have hiL : T + g ≤ L i := by
        rcases hsep i hi''.1 hi'.2 with h|h
        · have := hi''.2
          have := hi'.2
          omega
        · exact h
      unfold f
      rw [abs_mul, abs_div, abs_of_pos (pow_pos hb0 _), abs_of_pos (pow_pos hb0 _),
        ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ = |p i| * (b:ℝ)^(T+g) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul (hsize i hi''.1) (pow_le_pow_right₀ hb1 hiL)
          (by positivity) hC
    · rw [← mul_div_assoc]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht' hC)
        (by positivity)).trans hright
  have hmain : δ ≤ |(∑ i ∈ u, f i) + (∑ i ∈ m, f i)| := by
    have hu (i) (hi : i ∈ u) : L i + g ≤ T := by
      obtain ⟨his,hlt⟩ := mem_filter.mp hi
      exact (hsep i his hlt.ne).resolve_right (by omega)
    rcases early_dichotomy hb hD u p L (fun i hi => hd i (mem_filter.mp hi).1) hu with h|h
    · change ∑ i ∈ u, f i = 0 at h
      rw [h, zero_add, hmid, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact hr.trans (le_mul_of_one_le_left (abs_nonneg _) hm)
    · have hu' : (s.card:ℝ) * C + δ < |∑ i ∈ u, f i| :=
        lt_of_mul_lt_mul_right (hleft.trans_le h) (by positivity)
      have hmr : |∑ i ∈ m, f i| ≤ (s.card:ℝ) * C := by
        rw [hmid, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul hm' (by rw [← heq a ha he]; exact hsize a ha) (abs_nonneg _) (by positivity)
      have hf := abs_sub_abs_le_abs_sub (∑ i ∈ u, f i) (-(∑ i ∈ m, f i))
      rw [abs_neg, sub_neg_eq_add] at hf
      linarith
  rw [hsplit]
  have hf := abs_sub_abs_le_abs_sub ((∑ i ∈ u, f i) + ∑ i ∈ m, f i) (-(∑ i ∈ t, f i))
  rw [abs_neg, sub_neg_eq_add] at hf
  linarith

end PolySeam
