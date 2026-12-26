module
public import PolySeam.PhaseInput

@[expose] public section

/-!
# Rational computation of calendar coefficients

Equality of two positive leading coefficients is decided by comparing a
common integral power. To approximate a leading coefficient, bisect on an
integer grid and test each midpoint by raising it to the degree. For the
second coefficient, a finite geometric sum reduces every required operation
to the same bisection and rational arithmetic.
-/

namespace PolySeam

open Finset
namespace PhaseInput

def bisectGrid (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if test mid then bisectGrid test fuel mid hi
    else bisectGrid test fuel lo mid

private theorem bisectGrid_spec (test : ℕ → Bool) (z : ℝ)
    (htest : ∀ j : ℕ, test j = true ↔ (j : ℝ) ≤ z)
    (fuel lo hi : ℕ) (hlo : (lo : ℝ) ≤ z) (hhi : z ≤ (hi : ℝ))
    (hgap : hi ≤ lo + 2^fuel) :
    (bisectGrid test fuel lo hi : ℝ) ≤ z ∧ z ≤ (bisectGrid test fuel lo hi : ℝ) + 1 := by
  induction fuel generalizing lo hi with
  | zero =>
    rw [pow_zero] at hgap
    exact ⟨hlo, hhi.trans (by rw [bisectGrid]; exact_mod_cast hgap)⟩
  | succ fuel ih =>
    rw [pow_succ] at hgap
    rw [bisectGrid]
    dsimp only
    split
    · rename_i hm
      exact ih _ _ ((htest _).mp hm) hhi (by omega)
    · rename_i hm
      exact ih _ _ hlo (le_of_not_ge (mt (htest _).mpr hm)) (by omega)

def gridApprox (d : ℕ) (q : ℚ) (N : ℕ) : ℚ :=
  let cap := (⌈q⌉₊ + 1) * N
  let Q := q * (N : ℚ)^d
  let test := fun j : ℕ => decide ((j : ℚ)^d ≤ Q)
  (bisectGrid test (cap.log2 + 1) 0 cap : ℚ) / N

private theorem gridApprox_spec {y : ℝ} {d : ℕ} {q : ℚ} (hd : 0 < d)
    (hy : 0 < y) (hyq : y^d = (q : ℝ)) {N : ℕ} (hN : 0 < N) :
    |y - (gridApprox d q N : ℝ)| ≤ 1 / (N : ℝ) := by
  let cap := (⌈q⌉₊ + 1) * N
  let test := fun j : ℕ => decide ((j : ℚ)^d ≤ q * (N : ℚ)^d)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have htest (j : ℕ) : test j = true ↔ (j : ℝ) ≤ y * N := by
    rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg j) (mul_pos hy hN').le hd.ne', mul_pow, hyq]
    unfold test
    rw [decide_eq_true_eq, ← Rat.cast_le (K := ℝ)]
    push_cast
    rfl
  have hhi : y * N ≤ (cap : ℝ) := by
    unfold cap
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ hN'.le
    rcases le_total y 1 with h | h
    · exact h.trans (le_add_of_nonneg_left (by positivity))
    have hq := (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil q)
    rw [Rat.cast_natCast] at hq
    exact ((le_self_pow₀ h hd.ne').trans (hyq.le.trans hq)).trans
      (le_add_of_nonneg_right zero_le_one)
  have ⟨h₁, h₂⟩ := bisectGrid_spec test (y * N) htest (cap.log2 + 1) 0 cap
    (by rw [Nat.cast_zero]; positivity) hhi (by rw [zero_add]; exact Nat.lt_log2_self.le)
  change |y - (((bisectGrid test (cap.log2 + 1) 0 cap : ℚ) / N : ℚ) : ℝ)| ≤ _
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, abs_of_nonneg
    (sub_nonneg.mpr ((div_le_iff₀ hN').mpr h₁)), sub_div' hN'.ne', div_le_div_iff_of_pos_right hN']
  linarith only [h₂]


variable {ι : Type} (a : PhaseInput ι)

/-- A rational expression for the `d`-th power of the primary coefficient. -/
def power (x : ι × ℤ) : ℚ :=
  (a.d x.1 : ℚ) ^ a.d x.1 * ((a.b : ℚ)^x.2 / a.c x.1)

private theorem w_positive (ha : a.Valid) (x : ι × ℤ) : 0 < a.w x :=
  lead_pos (Nat.cast_pos.mpr (Nat.zero_lt_one.trans ha.hb)) (ha.hd x.1)
    (by exact_mod_cast ha.hc x.1) x.2

theorem w_pow (ha : a.Valid) (x : ι × ℤ) : a.w x ^ a.d x.1 = (a.power x : ℝ) := by
  have h₁ : (0 : ℝ) < a.b := Nat.cast_pos.mpr (Nat.zero_lt_one.trans ha.hb)
  have h₂ : (0 : ℝ) < a.c x.1 := by exact_mod_cast ha.hc x.1
  rw [w, lead, one_div, mul_pow, Real.rpow_inv_natCast_pow
    (div_pos (zpow_pos h₁ x.2) h₂).le (ha.hd x.1).ne', power]
  push_cast
  rfl

/-- Decides exact coincidence in the primary coefficient, including ties
between different degrees. -/
def same (x y : ι × ℤ) : Bool :=
  decide (a.power x ^ a.d y.1 = a.power y ^ a.d x.1)

theorem same_iff (ha : a.Valid) (x y : ι × ℤ) : a.same x y = true ↔ a.w x = a.w y := by
  rw [same, decide_eq_true_eq, ← Rat.cast_inj (α := ℝ), Rat.cast_pow, Rat.cast_pow,
    ← a.w_pow ha x, ← a.w_pow ha y, ← pow_mul, ← pow_mul, Nat.mul_comm (a.d y.1),
    pow_left_inj₀ (a.w_positive ha x).le (a.w_positive ha y).le
      (Nat.mul_pos (ha.hd x.1) (ha.hd y.1)).ne']


/-- A finite geometric sum removes the apparent division by an irrational
number in `second`. Every term on the right can use the primary grid. -/
theorem m_eq_sum (ha : a.Valid) (x : ι × ℤ) :
    a.m x = ((x.2 : ℝ) * a.w x -
      (∑ j ∈ range (a.d x.1), a.w (x.1, x.2 + j)) / ((a.b : ℝ) - 1)) / a.d x.1 := by
  let d := a.d x.1
  let c := (a.c x.1 : ℝ)
  let s := calendarRoot d (a.b : ℝ)
  let α := calendarRoot d (1 / c)
  have hd : 0 < d := ha.hd x.1
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hc : 0 < c := by unfold c; exact_mod_cast ha.hc x.1
  have hs : 1 < s := calendarRoot_gt_one hd ha.hb
  have hs0 := zero_lt_one.trans hs
  have hsd : s ^ d = (a.b : ℝ) := calendarRoot_pow_degree hd (Nat.cast_nonneg _)
  have hα : 0 < α := Real.rpow_pos_of_pos (one_div_pos.mpr hc) _
  have hαd : α ^ d = 1 / c := calendarRoot_pow_degree hd (one_div_pos.mpr hc).le
  have hs1 := sub_pos.mpr hs
  have hb1 : 0 < (a.b : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast ha.hb)
  have hsum : (∑ j ∈ range d, a.w (x.1, x.2 + j)) / ((a.b : ℝ) - 1) = a.w x / (s - 1) := by
    have aux (j : ℕ) : a.w (x.1, x.2 + j) = a.w x * s^j := by
      change lead a.b d c (x.2 + (j : ℤ)) = lead a.b d c x.2 * s^j
      rw [lead_eq_roots hd hα hs0 hαd hsd, lead_eq_roots hd hα hs0 hαd hsd,
        zpow_add₀ hs0.ne', zpow_natCast]
      ring
    simp_rw [aux]
    rw [← mul_sum, div_eq_div_iff hb1.ne' hs1.ne', mul_assoc, geom_sum_mul, hsd]
  rw [hsum]
  change second a.b d c x.2 =
    ((x.2 : ℝ) * lead a.b d c x.2 - lead a.b d c x.2 / (s - 1)) / d
  rw [second_eq_roots hd hα hs0 hαd hsd, lead_eq_roots hd hα hs0 hαd hsd]
  field_simp

def grid (N : ℕ) (x : ι × ℤ) : ℚ := gridApprox (a.d x.1) (a.power x) N

private theorem grid_spec (ha : a.Valid) {N : ℕ} (hN : 0 < N) (x : ι × ℤ) :
    |a.w x - (a.grid N x : ℝ)| ≤ 1 / (N : ℝ) :=
  gridApprox_spec (ha.hd x.1) (a.w_positive ha x) (a.w_pow ha x) hN

def gridSecond (N : ℕ) (x : ι × ℤ) : ℚ :=
  ((x.2 : ℚ) * a.grid N x -
    (∑ j ∈ range (a.d x.1), a.grid N (x.1, x.2 + j)) / ((a.b : ℚ) - 1)) / a.d x.1

private theorem gridSecond_spec (ha : a.Valid) {N : ℕ} (hN : 0 < N) (x : ι × ℤ) :
    |a.m x - (a.gridSecond N x : ℝ)| ≤ (|(x.2 : ℝ)| + 1) / (N : ℝ) := by
  let d := a.d x.1
  let e (y : ι × ℤ) := a.w y - (a.grid N y : ℝ)
  let E := ∑ j ∈ range d, e (x.1, x.2 + j)
  have hb : (1 : ℝ) ≤ (a.b : ℝ) - 1 := by
    have h : (2 : ℝ) ≤ a.b := by exact_mod_cast ha.hb
    linarith
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast ha.hd x.1
  have hd0 := zero_lt_one.trans_le hd
  have hb0 := zero_lt_one.trans_le hb
  have he : |E| ≤ (d : ℝ) * (1 / (N : ℝ)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [card_range, nsmul_eq_mul] using
      sum_le_card_nsmul (range d) (fun j => |e (x.1, x.2 + j)|) (1 / (N : ℝ))
        (fun j _ => a.grid_spec ha hN (x.1, x.2 + j))
  have hdiff : a.m x - (a.gridSecond N x : ℝ) =
      ((x.2 : ℝ) * e x - E / ((a.b : ℝ) - 1)) / d := by
    rw [a.m_eq_sum ha, gridSecond]
    simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
      Rat.cast_sum, Rat.cast_one, E, e, d, sum_sub_distrib]
    ring
  rw [hdiff, abs_div, abs_of_pos hd0]
  refine (div_le_iff₀ hd0).mpr ((abs_sub _ _).trans ?_)
  rw [abs_mul, abs_div, abs_of_pos hb0]
  have hf : |(x.2 : ℝ)| * |e x| ≤ |(x.2 : ℝ)| * (1 / (N : ℝ)) * d :=
    (mul_le_mul_of_nonneg_left (a.grid_spec ha hN x) (abs_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) hd)
  have hg := (div_le_self (abs_nonneg E) hb).trans he
  exact (add_le_add hf hg).trans (le_of_eq (by ring))

/-- A rational pair with coordinatewise error at most `1/(k+1)`. -/
def approx (k : ℕ) (x : ι × ℤ) : ℚ × ℚ :=
  let N := (k + 1) * (x.2.natAbs + 1)
  (a.grid N x, a.gridSecond N x)

theorem approx_spec (ha : a.Valid) (k : ℕ) (x : ι × ℤ) :
    |a.w x - ((a.approx k x).1 : ℝ)| ≤ 1 / ((k : ℝ) + 1) ∧
    |a.m x - ((a.approx k x).2 : ℝ)| ≤ 1 / ((k : ℝ) + 1) := by
  let N := (k + 1) * (x.2.natAbs + 1)
  have hN : 0 < N := by unfold N; positivity
  have h : (|(x.2 : ℝ)| + 1) / (N : ℝ) = 1 / ((k : ℝ) + 1) := by
    unfold N
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one,
      Nat.cast_natAbs, Int.cast_abs]
    have hh : 0 < |(x.2 : ℝ)| + 1 := by positivity
    field_simp
  refine ⟨(a.grid_spec ha hN x).trans ?_, (a.gridSecond_spec ha hN x).trans h.le⟩
  rw [← h]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (by positivity)


private theorem sum_grid_error {β : Type} (f : β → ℝ) (g : β → ℚ)
    (k : ℕ) (h : ∀ x, |f x - (g x : ℝ)| ≤ 1 / ((k : ℝ) + 1)) (u : List β) :
    |(u.map f).sum - ((u.map g).sum : ℝ)| ≤ (u.length : ℝ) / ((k : ℝ) + 1) := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add (h x) ih).trans (le_of_eq (by ring)))

/-- Approximate the sum of primary coefficients over a word. -/
def aw (k : ℕ) (u : List (ι × ℤ)) : ℚ :=
  (u.map fun x => (a.approx k x).1).sum

/-- Approximate the sum of secondary coefficients over a word. -/
def am (k : ℕ) (u : List (ι × ℤ)) : ℚ :=
  (u.map fun x => (a.approx k x).2).sum

theorem aw_spec (ha : a.Valid) (k : ℕ) (u : List (ι × ℤ)) :
    |(u.map a.w).sum - (a.aw k u : ℝ)| ≤ (u.length : ℝ) / ((k : ℝ) + 1) :=
  sum_grid_error a.w (fun x => (a.approx k x).1) k (fun x => (a.approx_spec ha k x).1) u

theorem am_spec (ha : a.Valid) (k : ℕ) (u : List (ι × ℤ)) :
    |(u.map a.m).sum - (a.am k u : ℝ)| ≤ (u.length : ℝ) / ((k : ℝ) + 1) :=
  sum_grid_error a.m (fun x => (a.approx k x).2) k (fun x => (a.approx_spec ha k x).2) u

end PhaseInput
end PolySeam

#print axioms PolySeam.PhaseInput.same_iff
#print axioms PolySeam.PhaseInput.approx_spec
#print axioms PolySeam.PhaseInput.aw_spec
#print axioms PolySeam.PhaseInput.am_spec
