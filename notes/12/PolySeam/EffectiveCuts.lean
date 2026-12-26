module

public import PolySeam.GroupCuts

@[expose] public section

/-! # Explicit consecutive cuts

If a nonempty sum of nonzero real terms vanishes, a maximal term and a
minimal term have opposite signs and comparable sizes. For terms with
different second coordinates, the ratio of their sizes changes too fast
to be comparable at two distinct cuts in our interval. Permutations of
the same word give identical terms. Thus a pigeonhole argument works
directly on the original words, with no choice of representatives.
-/

namespace PolySeam
open Finset

/-- A sufficient starting point for a block of `J^2 + 1` cuts.
`J` counts words, `A` bounds the linear position error, `C` bounds
the amplitudes and their reciprocals, `1/L` separates unequal second
coordinates, and `N` is the starting point of the input estimates. -/
def effectiveCutThreshold (J A C L N : ℕ) : ℕ :=
  N + 4 + J ^ 2 + L * (8 * A + (J * C ^ 2) ^ 2)

theorem effectiveCutThreshold_mono {J A C L N J' A' C' L' N' : ℕ}
    (hJ : J ≤ J') (hA : A ≤ A') (hC : C ≤ C') (hL : L ≤ L') (hN : N ≤ N') :
    effectiveCutThreshold J A C L N ≤ effectiveCutThreshold J' A' C' L' N' := by
  unfold effectiveCutThreshold
  gcongr

private theorem comparable_extremes {α : Type} (F : Finset α) (hF : F.Nonempty)
    (f : α → ℝ) (hne : ∀ i ∈ F, f i ≠ 0) (hz : ∑ i ∈ F, f i = 0) :
    ∃ i ∈ F, ∃ j ∈ F, f i ≠ f j ∧ |f i| ≤ F.card * |f j| ∧ |f j| ≤ F.card * |f i| := by
  obtain ⟨i, hi, hmax⟩ := F.exists_max_image f hF
  obtain ⟨j, hj, hmin⟩ := F.exists_min_image f hF
  have hc : 0 < (F.card : ℝ) := by exact_mod_cast card_pos.mpr hF
  have hpos : 0 ≤ f i := by
    have h := sum_le_sum hmax
    rw [sum_const, nsmul_eq_mul, hz] at h
    exact nonneg_of_mul_nonneg_right h hc
  have hneg : f j ≤ 0 := by
    have h := sum_le_sum hmin
    rw [sum_const, nsmul_eq_mul, hz] at h
    exact nonpos_of_mul_nonpos_right h hc
  refine ⟨i, hi, j, hj, (hneg.trans_lt (lt_of_le_of_ne hpos (hne i hi).symm)).ne', ?_, ?_⟩
  · have h := single_le_sum (f := fun a => f a - f j)
      (fun a ha => sub_nonneg.mpr (hmin a ha)) hi
    rw [sum_sub_distrib, hz, sum_const, nsmul_eq_mul] at h
    rw [abs_of_nonneg hpos, abs_of_nonpos hneg]
    linarith
  · have h := single_le_sum (f := fun a => f i - f a)
      (fun a ha => sub_nonneg.mpr (hmax a ha)) hj
    rw [sum_sub_distrib, hz, sum_const, nsmul_eq_mul] at h
    rw [abs_of_nonneg hpos, abs_of_nonpos hneg]
    linarith

private theorem square_le_power {b n : ℕ} (hb : 1 < b) (hn : 4 ≤ n) : n ^ 2 ≤ b ^ n := by
  refine le_trans ?_ (Nat.pow_le_pow_left (show 2 ≤ b from hb) n)
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    nlinarith

private theorem increment_bound {b A L G n i j : ℕ} (hb : 1 < b) (hL : 0 < L)
    (hn : 4 ≤ n) (hmin : L * (8 * A + G) ≤ n) (hi : n ≤ i) (hij : i < j) :
    8 * (A : ℝ) * n + G ≤ 1 / (L : ℝ) * ((b : ℝ) ^ j - (b : ℝ) ^ i) := by
  have hb0 : 0 < b := by omega
  have hm : (8 * A * n + G) * L ≤ n ^ 2 := by
    calc
      _ ≤ (8 * A * n + G * n) * L := by gcongr; exact Nat.le_mul_of_pos_right G (by omega)
      _ = L * (8 * A + G) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hmin
      _ = n ^ 2 := by ring
  have hp : (8 * A * n + G) * L + b ^ i ≤ b ^ j := by
    calc
      _ ≤ b ^ i + b ^ i := Nat.add_le_add_right
        (hm.trans ((square_le_power hb hn).trans (Nat.pow_le_pow_right hb0 hi))) _
      _ = b ^ i * 2 := by ring
      _ ≤ b ^ i * b := Nat.mul_le_mul_left _ hb
      _ = b ^ (i+1) := (pow_succ _ _).symm
      _ ≤ b ^ j := Nat.pow_le_pow_right hb0 hij
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (show 0 < (L : ℝ) by positivity), le_sub_iff_add_le]
  exact_mod_cast hp

private theorem exponent_gap {b A L G n i j : ℕ} (hb : 1 < b) (hL : 0 < L)
    (hn : 4 ≤ n) (hmin : L * (8 * A + G) ≤ n) (hi : n ≤ i) (hij : i < j) (hj : j ≤ 2 * n)
    (X Y : ℕ → ℕ) (R : ℕ → ℝ) (x y : ℝ) (hxy : 1 / (L : ℝ) ≤ y - x)
    (hX : ∀ t ≥ n, |(X t : ℝ) - R t - x * (b : ℝ) ^ t| ≤ (A : ℝ) * t)
    (hY : ∀ t ≥ n, |(Y t : ℝ) - R t - y * (b : ℝ) ^ t| ≤ (A : ℝ) * t) :
    Y i + X j + G ≤ X i + Y j := by
  have hpow : 0 ≤ (b : ℝ) ^ j - (b : ℝ) ^ i :=
    sub_nonneg.mpr (pow_le_pow_right₀ (by exact_mod_cast hb.le) hij.le)
  have h := (increment_bound hb hL hn hmin hi hij).trans
    (mul_le_mul_of_nonneg_right hxy hpow)
  have hAi : (A : ℝ) * i ≤ A * (2 * (n : ℝ)) := by
    exact_mod_cast Nat.mul_le_mul_left A (hij.le.trans hj)
  have hAj : (A : ℝ) * j ≤ A * (2 * (n : ℝ)) := by
    exact_mod_cast Nat.mul_le_mul_left A hj
  have hj' := hi.trans hij.le
  have hg : (Y i : ℝ) + X j + G ≤ X i + Y j := by
    linarith only [h, hAi, hAj, (abs_le.mp (hX i hi)).1, (abs_le.mp (hY i hi)).2,
      (abs_le.mp (hX j hj')).2, (abs_le.mp (hY j hj')).1]
  exact_mod_cast hg

/-- Remove one bounded amplitude from each side of a comparison. -/
private theorem compare_without_amplitudes {b C J : ℝ} (hb : 0 < b) (hC : 0 < C) (hJ : 0 ≤ J)
    {x y a d : ℝ} {i j : ℕ} (ha : 1 / C ≤ |a|) (hd : |d| ≤ C)
    (h : |x * a / b ^ i| ≤ J * |y * d / b ^ j|) :
    |x| * b ^ j ≤ J * C ^ 2 * (|y| * b ^ i) := by
  rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos (pow_pos hb i),
    abs_of_pos (pow_pos hb j), ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)] at h
  calc
    _ = |x| * (1 / C) * b ^ j * C := by field_simp
    _ ≤ |x| * |a| * b ^ j * C := by gcongr
    _ ≤ J * (|y| * |d|) * b ^ i * C := mul_le_mul_of_nonneg_right h hC.le
    _ ≤ J * (|y| * C) * b ^ i * C := by gcongr
    _ = _ := by ring

/-- Cross multiplying two comparisons cancels the unknown polynomial coefficients. -/
private theorem inconsistent_comparisons {b J C X₁ X₂ Y₁ Y₂ : ℕ} (hb : 1 < b)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hgap : Y₁ + X₂ + (J * C ^ 2) ^ 2 ≤ X₁ + Y₂)
    (h₁ : |y| * (b : ℝ) ^ X₁ ≤ J * (C : ℝ) ^ 2 * (|x| * (b : ℝ) ^ Y₁))
    (h₂ : |x| * (b : ℝ) ^ Y₂ ≤ J * (C : ℝ) ^ 2 * (|y| * (b : ℝ) ^ X₂)) :
    False := by
  have hb' : 1 < (b : ℝ) := by exact_mod_cast hb
  have hpow : ((J : ℝ) * (C : ℝ) ^ 2) ^ 2 < (b : ℝ) ^ ((J * C ^ 2) ^ 2) := by
    exact_mod_cast Nat.lt_pow_self (n := (J * C ^ 2) ^ 2) hb
  have hh : (b : ℝ) ^ (Y₁ + X₂) * ((J : ℝ) * (C : ℝ) ^ 2) ^ 2 < (b : ℝ) ^ (X₁ + Y₂) := by
    refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ hb'.le hgap)
    rw [pow_add (b : ℝ) (Y₁ + X₂)]
    exact mul_lt_mul_of_pos_left hpow (by positivity)
  have h := mul_lt_mul_of_pos_left hh (show 0 < |x| * |y| by positivity)
  have hm := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  apply h.not_ge
  rw [pow_add, pow_add]
  convert hm using 1 <;> ring

private theorem separated_extremes {α : Type} (F : Finset α) (hF : F.Nonempty)
    (f m : α → ℝ) (δ : ℝ) (hne : ∀ i ∈ F, f i ≠ 0) (hz : ∑ i ∈ F, f i = 0)
    (hsep : ∀ i ∈ F, ∀ j ∈ F, f i ≠ f j → δ ≤ |m i - m j|) :
    ∃ i ∈ F, ∃ j ∈ F, δ ≤ m j - m i ∧
      |f i| ≤ F.card * |f j| ∧ |f j| ≤ F.card * |f i| := by
  obtain ⟨i, hi, j, hj, hdiff, hi', hj'⟩ := comparable_extremes F hF f hne hz
  rcases le_abs.mp (hsep i hi j hj hdiff) with h | h
  · exact ⟨j, hj, i, hi, h, hj', hi'⟩
  · rw [neg_sub] at h
    exact ⟨i, hi, j, hj, h, hi', hj'⟩

private theorem repeated_pair {α : Type} (F : Finset α) (P : ℕ → α → α → Prop)
    (h : ∀ i : Fin (F.card ^ 2 + 1), ∃ x ∈ F, ∃ y ∈ F, P i.val x y) :
    ∃ i j : Fin (F.card ^ 2 + 1), i < j ∧ ∃ x ∈ F, ∃ y ∈ F, P i.val x y ∧ P j.val x y := by
  classical
  have hp (i : Fin (F.card ^ 2 + 1)) : ∃ z : ↥F × ↥F, P i.val z.1.val z.2.val := by
    obtain ⟨x, hx, y, hy, hxy⟩ := h i
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩
  choose pair hpair using hp
  have hc : Fintype.card (↥F × ↥F) < Fintype.card (Fin (F.card ^ 2 + 1)) := by
    simp [Fintype.card_prod, sq]
  obtain ⟨i, j, hij, he⟩ : ∃ i j, i < j ∧ pair i = pair j := by
    obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt pair hc
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i, j, hlt, he⟩
    · exact ⟨j, i, hgt, he.symm⟩
  have hj := hpair j
  rw [← he] at hj
  exact ⟨i, j, hij, _, (pair i).1.property, _, (pair i).2.property, hpair i, hj⟩

/-- Explicit pigeonhole bound for a finite collection of terms. The leading
part `R` cancels between any two terms. Only unequal terms need separation. -/
theorem effective_cuts {α : Type} {b : ℕ} (hb : 1 < b) (F : Finset α) (hF : F.Nonempty)
    (E : α → ℕ → ℕ) (a : ℕ → α → ℝ) (m z : α → ℝ) (R : ℕ → ℝ)
    (A C L N : ℕ) (hC : 0 < C) (hL : 0 < L)
    (hz : ∀ u ∈ F, z u ≠ 0)
    (hsep : ∀ n ≥ N, ∀ u ∈ F, ∀ v ∈ F,
      z u * a n u / (b : ℝ) ^ E u n ≠ z v * a n v / (b : ℝ) ^ E v n →
      1 / (L : ℝ) ≤ |m u - m v|)
    (herr : ∀ n ≥ N, ∀ u ∈ F,
      |(E u n : ℝ) - R n - m u * (b : ℝ) ^ n| ≤ (A : ℝ) * n)
    (hamp : ∀ n ≥ N, ∀ u ∈ F, 1 / (C : ℝ) ≤ |a n u| ∧ |a n u| ≤ (C : ℝ)) :
    ∀ n ≥ effectiveCutThreshold F.card A C L N, ∃ i : Fin (F.card ^ 2 + 1),
      ∑ v ∈ F, z v * a (n + i.val) v / (b : ℝ) ^ E v (n + i.val) ≠ 0 := by
  intro n hn
  unfold effectiveCutThreshold at hn
  have hN : N ≤ n := by omega
  have hb₀ : 0 < (b : ℝ) := by positivity
  have hC₀ : 0 < (C : ℝ) := by positivity
  let f (t : ℕ) (v : α) := z v * a t v / (b : ℝ) ^ E v t
  have hne (t : ℕ) (ht : N ≤ t) (u : α) (hu : u ∈ F) : f t u ≠ 0 := by
    have ha : 0 < |a t u| := (by positivity : 0 < 1 / (C : ℝ)).trans_le (hamp t ht u hu).1
    exact div_ne_zero (mul_ne_zero (hz u hu) (abs_pos.mp ha)) (by positivity)
  by_contra! hall
  let P (i : ℕ) (u v : α) := 1 / (L : ℝ) ≤ m v - m u ∧
    |f (n+i) u| ≤ F.card * |f (n+i) v| ∧ |f (n+i) v| ≤ F.card * |f (n+i) u|
  have hp (i : Fin (F.card ^ 2 + 1)) : ∃ u ∈ F, ∃ v ∈ F, P i.val u v := by
    have hi : N ≤ n + i.val := by omega
    exact separated_extremes F hF (f _) m _ (hne _ hi) (hall i) (hsep _ hi)
  obtain ⟨i, j, hij, u, hu, v, hv, hi, hj⟩ := repeated_pair F P hp
  have hni : N ≤ n + i.val := by omega
  have hnj : N ≤ n + j.val := by omega
  have hg : E v (n+i.val) + E u (n+j.val) + (F.card * C ^ 2) ^ 2 ≤
      E u (n+i.val) + E v (n+j.val) :=
    exponent_gap (n := n) (A := A) hb hL (by omega) (by omega) (by omega)
      (by omega) (by omega) (E u) (E v) R (m u) (m v) hi.1
      (fun t ht => herr t (hN.trans ht) u hu) (fun t ht => herr t (hN.trans ht) v hv)
  have h₁ := compare_without_amplitudes hb₀ hC₀ (Nat.cast_nonneg F.card)
    (hamp _ hni v hv).1 (hamp _ hni u hu).2 hi.2.2
  have h₂ := compare_without_amplitudes hb₀ hC₀ (Nat.cast_nonneg F.card)
    (hamp _ hnj u hu).1 (hamp _ hnj v hv).2 hj.2.1
  exact inconsistent_comparisons hb (hz u hu) (hz v hv) hg h₁ h₂

variable {ι : Type} {b : ℕ} (S : ι → Stream b)

/-- A version requiring explicit separation only for words inequivalent
under permutation. No asymptotic choice of representatives is involved. -/
theorem effective_group_cuts_of_perm (hb : 1 < b) (s : Finset (List ι))
    (hperm : ∀ t ∈ s, ∀ u ∈ s, t.Perm u → t = u)
    (F : Finset (List (ι × ℤ))) (hF : F.Nonempty)
    (hmem : ∀ u ∈ F, u.map Prod.fst ∈ s)
    (hw : ∀ u ∈ F, ∀ v ∈ F, (u.map (weight S)).sum = (v.map (weight S)).sum)
    (A C L N : ℕ) (hC : 0 < C) (hL : 0 < L)
    (hsep : ∀ u ∈ F, ∀ v ∈ F, ¬ u.Perm v →
      1 / (L : ℝ) ≤ |(u.map (correction S)).sum - (v.map (correction S)).sum|)
    (herr : ∀ n ≥ N, ∀ u ∈ F, |(target S u n : ℝ) - (u.map (weight S)).sum * radixScale b n -
      (u.map (correction S)).sum * (b : ℝ) ^ n| ≤ (A : ℝ) * n)
    (hamp : ∀ n ≥ N, ∀ u ∈ F, 1 / (C : ℝ) ≤ |amplitude S (realize S n u)| ∧
      |amplitude S (realize S n u)| ≤ (C : ℝ)) :
    ∀ n ≥ effectiveCutThreshold F.card A C L N,
      ∀ p : List ι → ℤ, (∀ t ∈ s, p t ≠ 0) →
        ∃ i : Fin (F.card ^ 2 + 1), ∑ v ∈ F, coeff S p (realize S (n+i.val) v) /
          (b : ℝ) ^ target S v (n+i.val) ≠ 0 := by
  intro n hn p hp
  obtain ⟨l, hl⟩ := hF
  let a (t : ℕ) (u : List (ι × ℤ)) := amplitude S (realize S t u)
  let m (u : List (ι × ℤ)) := (u.map (correction S)).sum
  let z (u : List (ι × ℤ)) : ℝ := p (u.map Prod.fst)
  let R (t : ℕ) := (l.map (weight S)).sum * radixScale b t
  have hz (u) (hu : u ∈ F) : z u ≠ 0 := Int.cast_ne_zero.mpr (hp _ (hmem _ hu))
  have hsame (t : ℕ) (u) (hu : u ∈ F) (v) (hv : v ∈ F) (h : u.Perm v) :
      z u * a t u / (b : ℝ) ^ target S u t = z v * a t v / (b : ℝ) ^ target S v t := by
    have h₁ : z u = z v := by
      unfold z
      rw [hperm _ (hmem _ hu) _ (hmem _ hv) (h.map Prod.fst)]
    have hr : (realize S t u).Perm (realize S t v) := h.map _
    have h₂ : a t u = a t v := (hr.map (fun x : ι × ℕ => (S x.1).u x.2)).prod_eq
    have h₃ : target S u t = target S v t := (hr.map (fun x : ι × ℕ => (S x.1).len x.2)).sum_eq
    rw [h₁, h₂, h₃]
  simp only [coeff, realize_fst]
  refine effective_cuts hb F ⟨l, hl⟩ (target S) a m z R A C L N hC hL hz ?_ ?_ hamp n hn
  · intro t _ u hu v hv h
    exact hsep u hu v hv (fun hp' => h (hsame t u hu v hv hp'))
  · intro t ht u hu
    unfold R m
    rw [hw l hl u hu]
    exact herr t ht u hu

/-- Explicit counterpart of `group_cuts`, uniform in all nonzero
coefficients on the fixed support. -/
theorem effective_group_cuts (hb : 1 < b) (s : Finset (List ι))
    (hperm : ∀ t ∈ s, ∀ u ∈ s, t.Perm u → t = u)
    (F : Finset (List (ι × ℤ))) (q : ℕ) (hF : F.Nonempty)
    (hmem : ∀ u ∈ F, u.map Prod.fst ∈ s ∧ u.length = q ∧
      ∀ v ∈ F, (v.map (correction S)).sum = (u.map (correction S)).sum → v.Perm u)
    (hw : ∀ u ∈ F, ∀ v ∈ F, (u.map (weight S)).sum = (v.map (weight S)).sum)
    (J A C L N : ℕ) (hJ : F.card ≤ J) (hC : 0 < C) (hL : 0 < L)
    (hsep : ∀ u ∈ F, ∀ v ∈ F, (u.map (correction S)).sum ≠ (v.map (correction S)).sum →
      1 / (L : ℝ) ≤ |(u.map (correction S)).sum - (v.map (correction S)).sum|)
    (herr : ∀ n ≥ N, ∀ u ∈ F, |(target S u n : ℝ) - (u.map (weight S)).sum * radixScale b n -
      (u.map (correction S)).sum * (b : ℝ) ^ n| ≤ (A : ℝ) * n)
    (hamp : ∀ n ≥ N, ∀ u ∈ F, 1 / (C : ℝ) ≤ |amplitude S (realize S n u)| ∧
      |amplitude S (realize S n u)| ≤ (C : ℝ)) :
    ∀ n ≥ effectiveCutThreshold J A C L N,
      ∀ p : List ι → ℤ, (∀ t ∈ s, p t ≠ 0) →
        ∃ i : Fin (J ^ 2 + 1), ∑ v ∈ F, coeff S p (realize S (n+i.val) v) /
          (b : ℝ) ^ target S v (n+i.val) ≠ 0 := by
  intro n hn p hp
  have hn' := (effectiveCutThreshold_mono hJ le_rfl le_rfl le_rfl le_rfl).trans hn
  have hsep' (u) (hu : u ∈ F) (v) (hv : v ∈ F) (hne : ¬ u.Perm v) :
      1 / (L : ℝ) ≤ |(u.map (correction S)).sum - (v.map (correction S)).sum| :=
    hsep u hu v hv (fun he => hne ((hmem v hv).2.2 u hu he))
  obtain ⟨i, hi⟩ := effective_group_cuts_of_perm S hb s hperm F hF
    (fun u hu => (hmem u hu).1) hw A C L N hC hL hsep' herr hamp n hn' p hp
  have hi' : i.val < J ^ 2 + 1 :=
    i.isLt.trans_le (Nat.add_le_add_right (Nat.pow_le_pow_left hJ 2) 1)
  exact ⟨⟨i.val, hi'⟩, hi⟩

end PolySeam
