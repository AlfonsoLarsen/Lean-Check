module

public import PolySeam.Words
public import PolySeam.Expansion

@[expose] public section

/-! # Uniform estimates for the coefficients and the isolation gap -/

namespace PolySeam
open Filter Topology

variable {ι : Type} {b : ℕ}

/-- A common absolute bound for every term belonging to the chosen support,
independent of all the widths. -/
theorem amplitude_upper [Fintype ι] (S : ι → Stream b) (s : Finset (List ι))
    (p : List ι → ℤ) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : List (ι × ℕ), v.length ≤ q → v.map Prod.fst ∈ s →
      |coeff S p v| ≤ C := by
  choose M hM hu _ using fun i => (S i).bound
  let U := 1 + ∑ i, M i
  let P := ∑ t ∈ s, |(p t : ℝ)|
  have hU : 1 ≤ U := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hM i).le)
  have hU0 := zero_le_one.trans hU
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hword (v : List (ι × ℕ)) : |amplitude S v| ≤ U ^ v.length := by
    induction v with
    | nil => simp [amplitude]
    | cons x v ih =>
      have hMx : M x.1 ≤ ∑ i, M i :=
        Finset.single_le_sum (fun i _ => (hM i).le) (Finset.mem_univ x.1)
      have hux : |(S x.1).u x.2| ≤ U :=
        (hu x.1 x.2).trans (hMx.trans (le_add_of_nonneg_left zero_le_one))
      rw [amp_cons, abs_mul, List.length_cons, pow_succ']
      exact mul_le_mul hux ih (abs_nonneg _) hU0
  refine ⟨P * U ^ q, mul_nonneg hP (pow_nonneg hU0 q), ?_⟩
  intro v hv hs
  rw [coeff, abs_mul]
  have hp : |(p (v.map Prod.fst) : ℝ)| ≤ P :=
    Finset.single_le_sum (f := fun t => |(p t : ℝ)|) (fun _ _ => abs_nonneg _) hs
  exact mul_le_mul hp ((hword v).trans (pow_le_pow_right₀ hU hv)) (abs_nonneg _) hP

/-- The selected word uses only positive widths eventually. Each factor
then contributes at least `1 - 1/b` in absolute value. -/
theorem amplitude_lower (S : ι → Stream b) (hb : 1 < b) (t : List (ι × ℤ)) (p : List ι → ℤ)
    (hp : p (t.map Prod.fst) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ |coeff S p (realize S n t)| := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  let a := 1 - 1 / (b : ℝ)
  have ha : 0 < a := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hb')).mpr hb')
  have hword (v : List (ι × ℕ)) (hv : ∀ x ∈ v, 0 < x.2) :
      a ^ v.length ≤ |amplitude S v| := by
    induction v with
    | nil => simp [amplitude]
    | cons x v ih =>
      have hux : a ≤ |(S x.1).u x.2| := by
        have hu := (S x.1).lower x.2 (hv x (List.mem_cons_self ..))
        unfold a
        linarith [neg_le_abs ((S x.1).u x.2)]
      rw [amp_cons, abs_mul, List.length_cons, pow_succ']
      exact mul_le_mul hux (ih (fun y hy => hv y (List.mem_cons_of_mem _ hy)))
        (pow_nonneg ha.le _) (abs_nonneg _)
  have hp' : 0 < |(p (t.map Prod.fst) : ℝ)| := abs_pos.mpr (by exact_mod_cast hp)
  refine ⟨|(p (t.map Prod.fst) : ℝ)| * a ^ t.length, mul_pos hp' (pow_pos ha _), ?_⟩
  filter_upwards [realize_range S t] with n hn
  rw [coeff, realize_fst, abs_mul]
  apply mul_le_mul_of_nonneg_left _ hp'.le
  simpa only [realize, List.length_map] using
    hword (realize S n t) (fun x hx => (hn x hx).1)

private theorem term_count_bound [DecidableEq ι] (s : Finset (List ι)) (q : ℕ)
    (hq : ∀ t ∈ s, t.length ≤ q) (C : ℝ) (hC : 0 ≤ C) (n : ℕ) (hn : 1 ≤ n) :
    ((terms (n^2) s).card : ℝ) * C ≤ ((s.card : ℝ) * 2^q * C) * (n : ℝ)^(2*q) := by
  have h2 : n ^ 2 + 1 ≤ 2 * n ^ 2 := by
    have := Nat.one_le_pow 2 n hn
    omega
  have hcard := (terms_card (n^2) s q hq).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 q))
  have hcard' : ((terms (n^2) s).card : ℝ) ≤ (s.card : ℝ) * (2 * (n : ℝ)^2)^q :=
    by exact_mod_cast hcard
  refine (mul_le_mul_of_nonneg_right hcard' hC).trans ?_
  rw [mul_pow, pow_mul]
  exact le_of_eq (by ring)

/-- Exponential isolation beats both the number of terms in the expansion
and the common denominator. The estimates hold simultaneously for every
denominator within the given bound. -/
theorem gap_budget [DecidableEq ι] (hb : 1 < b) (s : Finset (List ι)) (q : ℕ)
    (hq : ∀ t ∈ s, t.length ≤ q) (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, D ≤ b^(n^5) →
      (((terms (n^2) s).card : ℝ) * C + δ) * D < (b : ℝ)^(n^6) ∧
      ((terms (n^2) s).card : ℝ) * C / (b : ℝ)^(n^6) ≤ δ/2 := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hbp := zero_lt_one.trans hb'
  let K := (s.card : ℝ) * 2^q * C
  have ht := ((tendsto_pow_const_div_const_pow_of_one_lt (2*q) hb').const_mul K).add
    ((tendsto_const_nhds (x := δ)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb'))
  rw [mul_zero, zero_add] at ht
  filter_upwards [eventually_ge_atTop (2 : ℕ), ht.eventually_lt_const zero_lt_one,
    ht.eventually_lt_const (half_pos hδ)] with n hn h1 h2
  intro D hD
  have hcount := term_count_bound s q hq C hC n (by omega)
  have hpow : n + n^5 ≤ n^6 := by
    calc
      n + n^5 ≤ n^5 + n^5 := Nat.add_le_add_right (Nat.le_pow (by decide)) _
      _ = 2 * n^5 := by ring
      _ ≤ n * n^5 := Nat.mul_le_mul_right _ hn
      _ = n^6 := by ring
  have hD' : (D : ℝ) ≤ (b : ℝ)^(n^5) := by exact_mod_cast hD
  rw [← mul_div_assoc, ← add_div, div_lt_iff₀ (pow_pos hbp n), one_mul] at h1
  rw [← mul_div_assoc, ← add_div] at h2
  constructor
  · calc
      _ ≤ (((terms (n^2) s).card : ℝ) * C + δ) * (b : ℝ)^(n^5) :=
        mul_le_mul_of_nonneg_left hD' (by positivity)
      _ < (b : ℝ)^n * (b : ℝ)^(n^5) :=
        mul_lt_mul_of_pos_right (lt_of_le_of_lt (add_le_add_left hcount δ) h1)
          (pow_pos hbp _)
      _ ≤ (b : ℝ)^(n^6) := by rw [← pow_add]; exact pow_le_pow_right₀ hb'.le hpow
  · apply le_trans _ h2.le
    exact div_le_div₀ (by unfold K; positivity) (hcount.trans (le_add_of_nonneg_right hδ.le))
      (pow_pos hbp n) (pow_le_pow_right₀ hb'.le (Nat.le_pow (by decide)))

end PolySeam
