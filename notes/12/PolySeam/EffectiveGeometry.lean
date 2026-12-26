module
public import PolySeam.GeometryData

@[expose] public section

/-!
# Effective estimates on the words in a product

One cutoff controls positive widths, the error in each term of a calendar,
the product amplitudes and the omission of very small offsets. The estimate
for a single letter is uniform over every offset below the upper cutoff.
-/

namespace PolySeam.Effective

variable {ι : Type} {b B D L n R : ℕ} {S : ι → Stream b}

/-- Coefficient of the linear remainder for any retained word. -/
def geoA (B D R : ℕ) : ℕ := D * B * (B + R + 1)

/-- A common bound on the amplitude and its reciprocal. -/
def geoC (B D _L : ℕ) : ℕ := (2 * (B + 1))^D

theorem geoC_pos (B D L : ℕ) : 0 < geoC B D L := by unfold geoC; positivity

/-- First scale at which all geometric estimates hold. -/
def geoN (B D L R : ℕ) : ℕ :=
  B + R + 2 + 2 * (D + 1) * L * (phaseMax B R + B * (B + R + 1))

def Covers (S : ι → Stream b) (D L R : ℕ) : Prop :=
  (∀ i (k : ℤ), k < -(R : ℤ) → (S i).w k ≤ 1 / (↑((D+1)*L+20 : ℕ) : ℝ)) ∧
  ∀ i, (↑((D+1)*L+20 : ℕ) : ℝ) < (S i).w R

private structure Budget (S : ι → Stream b) (B D L R n : ℕ) : Prop where
  data : Data S B
  pos : 1 ≤ L
  large : B + R + 2 ≤ n
  rad : Covers S D L R
  total : 2 * (D + 1) * L * (phaseMax B R + B * (B + R + 1)) ≤ n

namespace Budget

private theorem scale_pos (h : Budget S B D L R n) : 0 < radixScale b n := by
  have hb := h.data.hb
  have hn : 0 < n := by have := h.large; omega
  unfold radixScale
  positivity

private theorem widths (h : Budget S B D L R n) (i : ι) :
    R < (S i).d * n ∧ (S i).d * n + R ≤ n^2 := by
  have hd := (S i).hd
  have hd' := h.data.degree i
  have hn := h.large
  have hm := Nat.le_mul_of_pos_left n hd
  have hq := Nat.mul_le_mul_right n (show (S i).d + 1 ≤ n by omega)
  rw [Nat.add_mul, one_mul] at hq
  rw [pow_two]
  omega

private theorem widthAt_eq (h : Budget S B D L R n) (x : ι × ℤ) (hx : x.2.natAbs ≤ R) :
    (widthAt (S x.1).d x.2 n : ℤ) = ((S x.1).d : ℤ) * n + x.2 ∧
    0 < widthAt (S x.1).d x.2 n ∧ widthAt (S x.1).d x.2 n ≤ n^2 := by
  obtain ⟨hd, hq⟩ := h.widths x.1
  unfold widthAt
  rw [← Nat.cast_mul]
  omega

private theorem rem (h : Budget S B D L R n) (i : ι) (j : ℕ) (k : ℤ)
    (hj : (j : ℤ) = ((S i).d : ℤ) * n + k) (hk : k ≤ (R : ℤ)) :
    |((S i).len j : ℝ) - ((S i).w k * radixScale b n + (S i).m k * (b : ℝ)^n)| ≤
      (↑(B * (B + R + 1) : ℕ) : ℝ) * n := by
  refine (h.data.err i n j k hj).trans ?_
  have hn := h.large
  have he := Nat.mul_le_mul_right n (h.data.degree i)
  have hr := Nat.le_mul_of_pos_right R (show 0 < n by omega)
  rw [← Nat.cast_mul] at hj
  have hj' : j + 1 ≤ (B + R + 1) * n := by
    rw [Nat.add_mul, Nat.add_mul, one_mul]
    omega
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj') (Nat.cast_nonneg B)

private theorem primary (h : Budget S B D L R n) (i : ι) (j : ℕ) (k : ℤ)
    (hj : (j : ℤ) = ((S i).d : ℤ) * n + k) (hk : k ≤ (R : ℤ)) :
    |((S i).len j : ℝ) - (S i).w k * radixScale b n| ≤
      radixScale b n / (2 * ((D : ℝ) + 1) * L) := by
  have h1 := h.rem i j k hj hk
  have h2 := h.data.upper i R k hk
  have hL := h.pos
  have hpow : (n : ℝ) ≤ (b : ℝ)^n := by
    exact_mod_cast Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left (show 2 ≤ b from h.data.hb) n)
  rw [← sub_add_cancel ((S i).len j : ℝ) ((S i).m k * (b : ℝ)^n), add_sub_right_comm,
    sub_sub, add_comm ((S i).m k * (b : ℝ)^n)]
  refine (abs_add_le _ _).trans (le_trans
    (add_le_add (d := (phaseMax B R : ℝ) * (b : ℝ)^n) (h1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))) ?_) ?_)
  · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (b : ℝ)^n)]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((D : ℝ) + 1) * L), radixScale]
    have he := Nat.mul_le_mul_right (b^n) h.total
    norm_cast
    exact le_trans (le_of_eq (by ring)) he

private theorem high (h : Budget S B D L R n) (i : ι) (j : ℕ)
    (hj : (S i).d * n + R ≤ j) :
    (L + 10) * (n * b^n) ≤ (S i).len j := by
  apply le_trans _ ((S i).mono hj)
  have h1 := (abs_sub_le_iff.mp (h.primary i ((S i).d * n + R) R (by push_cast; rfl) le_rfl)).2
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast h.pos
  have h2 : ((L : ℝ) + 11) ≤ (S i).w R := by
    refine le_trans ?_ (h.rad.2 i).le
    exact_mod_cast (show L + 11 ≤ (D + 1) * L + 20 by rw [Nat.add_mul, one_mul]; omega)
  have h3 : 1 ≤ 2 * ((D : ℝ) + 1) * L := by
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg D (α := ℝ)]) hL
  have h4 := h1.trans (div_le_self h.scale_pos.le h3)
  have h5 : (L + (10 : ℝ)) * radixScale b n ≤ (S i).len ((S i).d * n + R) := by
    linarith only [h4, mul_le_mul_of_nonneg_right h2 h.scale_pos.le]
  unfold radixScale at h5
  exact_mod_cast h5

private theorem low (h : Budget S B D L R n) (i : ι) (j : ℕ) (k : ℤ)
    (hj : (j : ℤ) = ((S i).d : ℤ) * n + k) (hk : k < -(R : ℤ)) :
    ((S i).len j : ℝ) ≤ 2 * (radixScale b n / (((D : ℝ) + 1) * L)) := by
  have h1 := (abs_sub_le_iff.mp (h.primary i j k hj (by omega))).1
  have hL := h.pos
  have h2 := h.rad.1 i k hk
  push_cast at h2
  have hf : 0 < ((D : ℝ) + 1) * L := by positivity
  have h3 := h2.trans (one_div_le_one_div_of_le hf (le_add_of_nonneg_right (by norm_num)))
  have h4 := mul_le_mul_of_nonneg_right h3 h.scale_pos.le
  rw [one_div, inv_mul_eq_div] at h4
  rw [mul_assoc] at h1
  have h5 := h1.trans (div_le_div_of_nonneg_left h.scale_pos.le hf
    (le_mul_of_one_le_left hf.le (by norm_num)))
  linarith only [h4, h5]

private theorem retained_range (h : Budget S B D L R n) (u : List (ι × ℤ))
    (hu : ∀ x ∈ u, x.2.natAbs ≤ R) :
    ∀ x ∈ realize S n u, 0 < x.2 ∧ x.2 ≤ n^2 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact (h.widthAt_eq y (hu y hy)).2

private theorem retained (h : Budget S B D L R n) (u : List (ι × ℤ))
    (hu : ∀ x ∈ u, x.2.natAbs ≤ R) :
    |(target S u n : ℝ) - (u.map (weight S)).sum * radixScale b n| ≤
      (u.length : ℝ) * (radixScale b n / (2 * ((D : ℝ) + 1) * L)) ∧
    |(target S u n : ℝ) - (u.map (weight S)).sum * radixScale b n -
      (u.map (correction S)).sum * (b : ℝ)^n| ≤
      (u.length : ℝ) * ((↑(B * (B + R + 1) : ℕ) : ℝ) * n) := by
  induction u with
  | nil => simp [target, realize, cost]
  | cons x u ih =>
    obtain ⟨hx, hu'⟩ := List.forall_mem_cons.mp hu
    have hw := (h.widthAt_eq x hx).1
    have hk : x.2 ≤ (R : ℤ) := by omega
    have h1 := h.primary x.1 _ x.2 hw hk
    have h2 := h.rem x.1 _ x.2 hw hk
    obtain ⟨ih1, ih2⟩ := ih hu'
    have ht : target S (x :: u) n = (S x.1).len (widthAt (S x.1).d x.2 n) + target S u n := by
      simp only [target, realize, List.map_cons, cost_cons]
    simp only [ht, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons, List.length_cons,
      weight, correction, add_mul, one_mul, add_sub_add_comm]
    constructor
    · refine (abs_add_le _ _).trans ?_
      rw [add_comm _ (radixScale b n / _)]
      exact add_le_add h1 ih1
    · rw [sub_sub]
      refine (abs_add_le _ _).trans ?_
      exact (add_le_add h2 ih2).trans (le_of_eq (add_comm _ _))

private theorem amp (h : Budget S B D L R n) (v : List (ι × ℕ))
    (hv : ∀ x ∈ v, 0 < x.2) :
    1 / (↑(2 * (B + 1) : ℕ) : ℝ)^v.length ≤ |amplitude S v| ∧
      |amplitude S v| ≤ (↑(2 * (B + 1) : ℕ) : ℝ)^v.length := by
  induction v with
  | nil => simp [amplitude]
  | cons x v ih =>
    obtain ⟨hx, hv'⟩ := List.forall_mem_cons.mp hv
    obtain ⟨ih1, ih2⟩ := ih hv'
    have hb : (2 : ℝ) ≤ b := by exact_mod_cast h.data.hb
    have h1 : 1 / (↑(2 * (B + 1) : ℕ) : ℝ) ≤ |(S x.1).u x.2| := by
      have h2 : (2 : ℝ) ≤ (↑(2 * (B + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ≤ 2 * (B + 1) by omega)
      have h3 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hb
      apply le_trans (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2)
      linarith only [(S x.1).lower x.2 hx, h3, neg_le_abs ((S x.1).u x.2)]
    have h2 : |(S x.1).u x.2| ≤ (↑(2 * (B + 1) : ℕ) : ℝ) :=
      (h.data.streams.amp x.1 x.2).trans (Nat.cast_le.mpr (by omega))
    rw [amp_cons, abs_mul, List.length_cons, pow_succ']
    constructor
    · simpa only [one_div, mul_inv] using mul_le_mul h1 ih1 (by positivity) (abs_nonneg _)
    · exact mul_le_mul h2 ih2 (abs_nonneg _) (by positivity)

/-- Decode offsets in the box and omit smaller terms. Equality of lengths
forces the omission step to have been skipped at every letter. -/
private theorem decode (h : Budget S B D L R n) (v : List (ι × ℕ))
    (hv : cost S v < (L + 10) * (n * b^n)) :
    ∃ u : List (ι × ℤ), u.length ≤ v.length ∧ (∀ x ∈ u, x.2.natAbs ≤ R) ∧
      (v.length ≤ u.length → v = realize S n u) ∧
      |(cost S v : ℝ) - (u.map (weight S)).sum * radixScale b n| ≤
        (v.length : ℝ) * (2 * (radixScale b n / (((D : ℝ) + 1) * L))) := by
  induction v with
  | nil => exact ⟨[], by simp [cost, realize]⟩
  | cons x v ih =>
    rw [cost_cons] at hv
    obtain ⟨u, hlu, hu, hdec, herror⟩ := ih (by omega)
    let k : ℤ := (x.2 : ℤ) - ((S x.1).d : ℤ) * n
    have hj : (x.2 : ℤ) = ((S x.1).d : ℤ) * n + k := by unfold k; ring
    have hk : k ≤ (R : ℤ) := by
      by_contra! hkr
      rw [← Nat.cast_mul] at hj
      exact (not_le.mpr hv) ((h.high x.1 x.2 (by omega)).trans (Nat.le_add_right _ _))
    by_cases hlo : k < -(R : ℤ)
    · refine ⟨u, hlu.trans (Nat.le_succ _), hu, ?_, ?_⟩
      · rw [List.length_cons]
        omega
      · rw [cost_cons, Nat.cast_add, add_sub_assoc, List.length_cons, Nat.cast_succ,
          add_mul, one_mul, add_comm ((v.length : ℝ) * _)]
        refine (abs_add_le _ _).trans (add_le_add ?_ herror)
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact h.low x.1 x.2 k hj hlo
    refine ⟨(x.1, k) :: u, Nat.succ_le_succ hlu, ?_, ?_, ?_⟩
    · rw [List.forall_mem_cons]
      exact ⟨by dsimp; omega, hu⟩
    · intro hlen
      have hj' : widthAt (S x.1).d k n = x.2 := by
        rw [widthAt, ← hj, Int.toNat_natCast]
      have hv' := hdec (Nat.le_of_succ_le_succ hlen)
      change x :: v = (x.1, widthAt (S x.1).d k n) :: realize S n u
      rw [hj', ← hv']
    · rw [cost_cons, Nat.cast_add, List.map_cons, List.sum_cons, add_mul, add_sub_add_comm,
        List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm ((v.length : ℝ) * _)]
      refine (abs_add_le _ _).trans (add_le_add ?_ herror)
      refine (h.primary x.1 x.2 k hj hk).trans ?_
      have hL := h.pos
      have hf : 0 < ((D : ℝ) + 1) * L := by positivity
      rw [mul_assoc (2 : ℝ)]
      exact (div_le_div_of_nonneg_left h.scale_pos.le hf
        (le_mul_of_one_le_left hf.le (by norm_num))).trans
        (le_mul_of_one_le_left (div_nonneg h.scale_pos.le hf.le) (by norm_num))

end Budget

/-- All word estimates valid from the computed scale onwards, irrespective
of empty blocks at small widths. -/
theorem geometry (h : Data S B) (hL : 1 ≤ L) (hR : Covers S D L R)
    (hn : geoN B D L R ≤ n) :
    Geometry S D L R (geoA B D R) (geoC B D L) n := by
  have g : Budget S B D L R n := by
    unfold geoN at hn
    exact ⟨h, hL, by omega, hR, by omega⟩
  have hsc := g.scale_pos
  have hden : 0 < (D : ℝ) + 1 := by positivity
  have hcount {k : ℕ} (hk : k ≤ D) : (k : ℝ) ≤ (D : ℝ) + 1 :=
    (Nat.cast_le.mpr hk).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨fun i => g.high i _ (g.widths i).2, fun u _ => g.retained_range u, ?_, ?_, ?_, ?_⟩
  · intro u hu hbox
    refine (g.retained u hbox).1.trans
      ((mul_le_mul_of_nonneg_right (hcount hu) (by positivity)).trans ?_)
    exact le_of_eq (by field_simp)
  · intro u hu hbox
    refine (g.retained u hbox).2.trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (by positivity)).trans ?_)
    unfold geoA
    push_cast
    exact le_of_eq (by ring)
  · intro u hu hbox
    have hv (x) (hx : x ∈ realize S n u) := (g.retained_range u hbox x hx).1
    obtain ⟨h₁, h₂⟩ := g.amp _ hv
    have hpow : (↑(2 * (B + 1) : ℕ) : ℝ)^(realize S n u).length ≤ geoC B D L := by
      rw [geoC, Nat.cast_pow]
      apply pow_le_pow_right₀
      · exact_mod_cast (show 1 ≤ 2 * (B + 1) by omega)
      · simpa only [realize, List.length_map] using hu
    exact ⟨(one_div_le_one_div_of_le (by positivity) hpow).trans h₁, h₂.trans hpow⟩
  · intro v hv
    rcases le_or_gt ((L + 10) * (n * b^n)) (cost S v) with hhi | hlo
    · exact Or.inl hhi
    obtain ⟨u, hu, hbox, hd, he⟩ := g.decode v hlo
    refine Or.inr ⟨u, hu, hbox, hd, he.trans ?_⟩
    refine (mul_le_mul_of_nonneg_right (hcount hv) (by positivity)).trans ?_
    exact le_of_eq (by field_simp)

end PolySeam.Effective

#print axioms PolySeam.Effective.geometry
