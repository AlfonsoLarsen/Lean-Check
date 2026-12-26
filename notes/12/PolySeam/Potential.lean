module
public import PolySeam.Base

@[expose] public section

/-! # Finite differences and fixed-width continuations

An integer sequence with vanishing differences of order `d + 1` has a
rational continuation of degree at most `d + 1` in the inverse radix offset.
The arithmetic identities allow arbitrary monotone boundaries, including
empty blocks. They do not require any approximation to the boundaries.
-/

namespace PolySeam

open Finset

/-- The `v`-th forward difference at the index `a`. -/
def fdiff : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, Q, a => Q a
  | v + 1, Q, a => fdiff v Q (a + 1) - fdiff v Q a

@[simp] theorem fdiff_zero (Q : ℕ → ℤ) (a : ℕ) : fdiff 0 Q a = Q a := rfl

theorem fdiff_succ (v : ℕ) (Q : ℕ → ℤ) (a : ℕ) :
    fdiff (v + 1) Q a = fdiff v Q (a + 1) - fdiff v Q a := rfl

theorem fdiff_cast_poly (P : Polynomial ℚ) (Q : ℕ → ℤ)
    (hQ : ∀ a : ℕ, (Q a : ℚ) = P.eval (a : ℚ)) (v a : ℕ) :
    (fdiff v Q a : ℚ) = (fwdDiff (1 : ℚ))^[v] P.eval (a : ℚ) := by
  induction v generalizing a with
  | zero => exact hQ a
  | succ v ih =>
    rw [fdiff_succ, Int.cast_sub, ih, ih, Function.iterate_succ_apply', fwdDiff,
      Nat.cast_add, Nat.cast_one]

/-- The difference hypothesis holds for all integer-valued rational polynomials.
For a domain starting at 1 use the shifted polynomial `P(X + 1)` at indices from 0. -/
theorem fdiff_poly_zero (P : Polynomial ℚ) (Q : ℕ → ℤ)
    (hQ : ∀ a : ℕ, (Q a : ℚ) = P.eval (a : ℚ)) (a : ℕ) :
    fdiff (P.natDegree + 1) Q a = 0 := by
  have h := fdiff_cast_poly P Q hQ (P.natDegree + 1) a
  rw [P.fwdDiff_iter_degree_add_one_eq_zero, Pi.zero_apply] at h
  exact_mod_cast h

/-- Fixed-width potential at radix `z`. In a block of width `h`, take `z = b^h`. -/
def potential (Q : ℕ → ℤ) (d z a : ℕ) : ℚ :=
  ∑ v ∈ range (d + 1), (fdiff v Q a : ℚ) / ((z : ℚ) - 1) ^ (v + 1)

/-- Integral numerator for the common denominator `(z - 1)^(d + 1)`. -/
def potentialNum (Q : ℕ → ℤ) (d z a : ℕ) : ℤ :=
  ∑ v ∈ range (d + 1), fdiff v Q a * ((z : ℤ) - 1) ^ (d - v)

theorem potential_den (Q : ℕ → ℤ) (d z a : ℕ) (hz : 1 < z) :
    potential Q d z a * ((z : ℚ) - 1) ^ (d + 1) = (potentialNum Q d z a : ℚ) := by
  have h₁ : 1 < (z : ℚ) := by exact_mod_cast hz
  have hne := (sub_pos.mpr h₁).ne'
  unfold potential potentialNum
  rw [sum_mul, Int.cast_sum]
  refine sum_congr rfl ?_
  intro v hv
  have hle := mem_range.mp hv
  have he : d + 1 = v + 1 + (d - v) := by omega
  rw [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_one, Int.cast_natCast,
    he, pow_add _ (v + 1) (d - v), ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hne)]

/-- The recurrence with the exact remainder of order `d + 1`. -/
theorem potential_remainder (Q : ℕ → ℤ) (d z a : ℕ) (hz : 1 < z) :
    (z : ℚ) * potential Q d z a - potential Q d z (a + 1) =
      (Q a : ℚ) - (fdiff (d + 1) Q a : ℚ) / ((z : ℚ) - 1) ^ (d + 1) := by
  have h₁ : 1 < (z : ℚ) := by exact_mod_cast hz
  have hne := (sub_pos.mpr h₁).ne'
  let f := fun v : ℕ => (fdiff v Q a : ℚ) / ((z : ℚ) - 1) ^ v
  have htel (m : ℕ) : ∑ v ∈ range m, (f v - f (v + 1)) = f 0 - f m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; ring
  unfold potential
  rw [mul_sum, ← sum_sub_distrib]
  calc
    _ = ∑ v ∈ range (d + 1), (f v - f (v + 1)) := by
      refine sum_congr rfl ?_
      intro v _
      dsimp only [f]
      rw [fdiff_succ, Int.cast_sub, pow_succ]
      field_simp
      ring
    _ = _ := by rw [htel]; simp only [f, fdiff_zero, pow_zero, div_one]

theorem potential_step (Q : ℕ → ℤ) (d z a : ℕ) (hz : 1 < z)
    (hq : fdiff (d + 1) Q a = 0) :
    (z : ℚ) * potential Q d z a = (Q a : ℚ) + potential Q d z (a + 1) := by
  apply sub_eq_iff_eq_add.mp
  rw [potential_remainder Q d z a hz, hq, Int.cast_zero, zero_div, sub_zero]

/-- Append `m` consecutive values starting at `a`, treating each as one digit in radix `z`. -/
def block (Q : ℕ → ℤ) (z a : ℕ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => (z : ℤ) * block Q z a m + Q (a + m)

/-- The block recurrence composes without introducing intermediate denominators. -/
theorem potential_block (Q : ℕ → ℤ) (d z a m : ℕ) (hz : 1 < z)
    (hq : ∀ n, fdiff (d + 1) Q n = 0) :
    (z : ℚ) ^ m * potential Q d z a = (block Q z a m : ℚ) + potential Q d z (a + m) := by
  induction m with
  | zero => simp [block]
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, mul_add, potential_step Q d z _ hz (hq _),
      block, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.add_assoc, add_assoc]

/-- A fractional form of the block identity indexed by the individual digits. -/
theorem potential_block_sum (Q : ℕ → ℤ) (d z a m : ℕ) (hz : 1 < z)
    (hq : ∀ n, fdiff (d + 1) Q n = 0) :
    (∑ j ∈ range m, (Q (a + j) : ℚ) / (z : ℚ) ^ (j + 1)) =
      potential Q d z a - potential Q d z (a + m) / (z : ℚ) ^ m := by
  have hn : (z : ℚ) ≠ 0 := by exact_mod_cast (show z ≠ 0 by omega)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ, ← Nat.add_assoc a m 1]
    have hs := potential_step Q d z (a + m) hz (hq _)
    field_simp
    linear_combination -hs

/-- Number of base-`b` digits occupied by the first `H` groups. -/
def position (A : ℕ → ℕ) (H : ℕ) : ℕ :=
  ∑ j ∈ range H, (j + 1) * (A (j + 1) - A j)

theorem position_succ (A : ℕ → ℕ) (H : ℕ) :
    position A (H + 1) = position A H + (H + 1) * (A (H + 1) - A H) :=
  sum_range_succ _ _

theorem position_add_sum (A : ℕ → ℕ) (H : ℕ) (hA : Monotone A) :
    position A H + ∑ j ∈ range H, A j = H * A H := by
  induction H with
  | zero => simp [position]
  | succ H ih =>
    have hl : (H + 1) * A H ≤ (H + 1) * A (H + 1) :=
      Nat.mul_le_mul_left (H + 1) (hA (Nat.le_succ H))
    rw [position_succ, sum_range_succ, Nat.mul_sub]
    rw [Nat.succ_mul, Nat.succ_mul] at hl
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

/-- Integer represented by all the blocks up to and including width `H`. -/
def prefixVal (Q : ℕ → ℤ) (b : ℕ) (A : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | H + 1 =>
    ((b : ℤ) ^ (H + 1)) ^ (A (H + 1) - A H) * prefixVal Q b A H +
      block Q (b ^ (H + 1)) (A H) (A (H + 1) - A H)

/-- Change of continuation at the boundary `A h`, for `h ≥ 1`. -/
def seam (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ) (h : ℕ) : ℚ :=
  potential Q d (b ^ (h + 1)) (A h) - potential Q d (b ^ h) (A h)

/-- The partial sum of seams equals the integer prefix with one rational continuation. -/
theorem finite_seam (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ) (H : ℕ)
    (hb : 1 < b) (hA : Monotone A) (hq : ∀ n, fdiff (d + 1) Q n = 0) :
    potential Q d b (A 0) +
      (∑ j ∈ range H, seam Q d b A (j + 1) / (b : ℚ) ^ position A (j + 1)) =
    ((prefixVal Q b A H : ℚ) + potential Q d (b ^ (H + 1)) (A H)) /
      (b : ℚ) ^ position A H := by
  have hb₀ : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  induction H with
  | zero => simp [position, prefixVal]
  | succ H ih =>
    have hz : 1 < b ^ (H + 1) := one_lt_pow₀ hb (Nat.succ_ne_zero H)
    have hs := potential_block Q d (b ^ (H + 1)) (A H) (A (H + 1) - A H) hz hq
    rw [Nat.add_sub_of_le (hA (Nat.le_succ H)), Nat.cast_pow] at hs
    rw [sum_range_succ, ← add_assoc, ih, seam, position_succ, pow_add (b : ℚ) (position A H),
      pow_mul (b : ℚ) (H + 1),
      prefixVal, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_natCast]
    field_simp
    linear_combination hs

/-- At a cut of width `H` one fixed-width denominator suffices, irrespective of
the number of earlier blocks or the length of any single block. -/
theorem finite_seam_den (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ) (H : ℕ)
    (hb : 1 < b) (hA : Monotone A) (hq : ∀ n, fdiff (d + 1) Q n = 0) :
    (potential Q d b (A 0) +
      ∑ j ∈ range H, seam Q d b A (j + 1) / (b : ℚ) ^ position A (j + 1)) *
      ((b : ℚ) ^ position A H * ((b : ℚ) ^ (H + 1) - 1) ^ (d + 1)) =
    ((prefixVal Q b A H * ((b : ℤ) ^ (H + 1) - 1) ^ (d + 1) +
      potentialNum Q d (b ^ (H + 1)) (A H) : ℤ) : ℚ) := by
  have hb₀ : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hz : 1 < b ^ (H + 1) := one_lt_pow₀ hb (Nat.succ_ne_zero H)
  have hs := potential_den Q d (b ^ (H + 1)) (A H) hz
  rw [Nat.cast_pow] at hs
  rw [finite_seam Q d b A H hb hA hq, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero _ hb₀), add_mul, hs, Int.cast_add, Int.cast_mul,
      Int.cast_pow, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one]

open Filter Topology

private theorem fdiff_iter (Q : ℕ → ℤ) (v a : ℕ) :
    (fwdDiff (1 : ℕ))^[v] Q a = fdiff v Q a := by
  induction v generalizing a with
  | zero => rfl
  | succ v ih => rw [Function.iterate_succ_apply', fwdDiff, fdiff_succ, ih, ih]

/-- Newton expansion at a moving origin, truncated at the degree bound. -/
theorem shift_eq_sum_fdiff (Q : ℕ → ℤ) (d a n : ℕ)
    (hq : ∀ i, fdiff (d + 1) Q i = 0) :
    Q (a + n) = ∑ k ∈ range (d + 1), (n.choose k : ℤ) * fdiff k Q a := by
  have hz (k : ℕ) (hk : d < k) (i : ℕ) : fdiff k Q i = 0 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    induction l generalizing i with
    | zero => exact hq i
    | succ l ih => rw [← Nat.add_assoc, fdiff_succ, ih, ih, sub_self]
  have hs := shift_eq_sum_fwdDiff_iter (1 : ℕ) Q n a
  simp only [mul_one, Nat.cast_id, nsmul_eq_mul, fdiff_iter] at hs
  rw [hs]
  rcases le_total n d with h | h
  · refine sum_subset (range_mono (Nat.succ_le_succ h)) ?_
    intro k _ hk
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hk; omega), Nat.cast_zero, zero_mul]
  · symm
    refine sum_subset (range_mono (Nat.succ_le_succ h)) ?_
    intro k _ hk
    rw [hz k (by simp only [mem_range] at hk; omega), mul_zero]

/-- Each fixed difference grows more slowly than a geometric progression. -/
theorem fdiff_div_pow_tendsto (Q : ℕ → ℤ) (d z v a : ℕ)
    (hz : 1 < z) (hq : ∀ i, fdiff (d + 1) Q i = 0) :
    Tendsto (fun m : ℕ => (fdiff v Q (a + m) : ℝ) / (z : ℝ) ^ m) atTop (𝓝 0) := by
  induction v generalizing a with
  | zero =>
    have hz' : 1 < (z : ℝ) := by exact_mod_cast hz
    have hk (k : ℕ) : Tendsto (fun m : ℕ => (m.choose k : ℝ) / (z : ℝ) ^ m)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_pow_const_div_const_pow_of_one_lt k hz') (fun n => by positivity) ?_
      intro n
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n k) (by positivity)
    let f (k m : ℕ) := ((m.choose k : ℝ) / (z : ℝ) ^ m) * (fdiff k Q a : ℝ)
    have ht : Tendsto (fun m => ∑ k ∈ range (d + 1), f k m) atTop (𝓝 0) := by
      have hh := tendsto_finsetSum (f := f) (a := fun _ => (0 : ℝ)) (range (d + 1))
        (fun k _ => by simpa only [zero_mul, f] using (hk k).mul_const (fdiff k Q a : ℝ))
      simpa only [sum_const_zero] using hh
    refine ht.congr (fun m => ?_)
    rw [fdiff_zero, shift_eq_sum_fdiff Q d a m hq, Int.cast_sum, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl ?_
    intro k _
    simp only [Int.cast_mul, Int.cast_natCast, f, div_eq_mul_inv]
    ring
  | succ v ih =>
    have hd := (ih (a + 1)).sub (ih a)
    rw [sub_zero] at hd
    refine hd.congr (fun m => ?_)
    rw [fdiff_succ, Int.cast_sub, sub_div, Nat.add_right_comm a m 1]

theorem potential_div_pow_tendsto (Q : ℕ → ℤ) (d z a : ℕ)
    (hz : 1 < z) (hq : ∀ i, fdiff (d + 1) Q i = 0) :
    Tendsto (fun m : ℕ => (potential Q d z (a + m) : ℝ) / (z : ℝ) ^ m)
      atTop (𝓝 0) := by
  let f (k m : ℕ) := (fdiff k Q (a + m) : ℝ) / (z : ℝ) ^ m / ((z : ℝ) - 1) ^ (k + 1)
  have hh := tendsto_finsetSum (f := f) (a := fun _ => (0 : ℝ)) (range (d + 1))
    (fun k _ => by simpa only [zero_div, f] using
      (fdiff_div_pow_tendsto Q d z k a hz hq).div_const (((z : ℝ) - 1) ^ (k + 1)))
  simp only [sum_const_zero] at hh
  refine hh.congr (fun m => ?_)
  rw [potential, Rat.cast_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl ?_
  intro k _
  simp only [f, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_sub, Rat.cast_natCast,
    Rat.cast_one]
  ring

/-- Real limit of the fixed-width series, even when the integer sequence has mixed signs. -/
theorem potential_tendsto (Q : ℕ → ℤ) (d z a : ℕ)
    (hz : 1 < z) (hq : ∀ i, fdiff (d + 1) Q i = 0) :
    Tendsto (fun m : ℕ => ∑ j ∈ range m, (Q (a + j) : ℝ) / (z : ℝ) ^ (j + 1))
      atTop (𝓝 (potential Q d z a : ℝ)) := by
  have h := (potential_div_pow_tendsto Q d z a hz hq).const_sub (potential Q d z a : ℝ)
  rw [sub_zero] at h
  refine h.congr (fun m => ?_)
  have hs := congrArg (fun x : ℚ => (x : ℝ)) (potential_block_sum Q d z a m hz hq)
  simpa only [Rat.cast_sum, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast,
    Rat.cast_natCast] using hs.symm

/-- Absolute summability for nonnegative integer-valued polynomials. -/
theorem potential_hasSum (Q : ℕ → ℤ) (d z a : ℕ)
    (hz : 1 < z) (hq : ∀ i, fdiff (d + 1) Q i = 0) (hpos : ∀ n, a ≤ n → 0 ≤ Q n) :
    HasSum (fun j : ℕ => (Q (a + j) : ℝ) / (z : ℝ) ^ (j + 1)) (potential Q d z a : ℝ) :=
  (hasSum_iff_tendsto_nat_of_nonneg
    (fun j => div_nonneg (by exact_mod_cast hpos (a + j) (Nat.le_add_right _ _)) (by positivity)) _).mpr
      (potential_tendsto Q d z a hz hq)

theorem potential_nonneg (Q : ℕ → ℤ) (d z a : ℕ)
    (hz : 1 < z) (hq : ∀ i, fdiff (d + 1) Q i = 0) (hpos : ∀ n, a ≤ n → 0 ≤ Q n) :
    0 ≤ potential Q d z a := by
  have hh := (potential_hasSum Q d z a hz hq hpos).nonneg
    (fun j => div_nonneg (by exact_mod_cast hpos (a + j) (Nat.le_add_right _ _)) (by positivity))
  exact_mod_cast hh

theorem potential_pos (Q : ℕ → ℤ) (d z a : ℕ)
    (hz : 1 < z) (hq : ∀ i, fdiff (d + 1) Q i = 0)
    (hpos : ∀ n, a ≤ n → 0 ≤ Q n) (ha : 0 < Q a) :
    0 < potential Q d z a := by
  have hh := potential_nonneg Q d z (a + 1) hz hq
    (fun n hn => hpos n (le_trans (Nat.le_succ _) hn))
  have hz' : (0 : ℚ) < z := by exact_mod_cast (show 0 < z by omega)
  apply pos_of_mul_pos_right _ hz'.le
  rw [potential_step Q d z a hz (hq a)]
  exact add_pos_of_pos_of_nonneg (by exact_mod_cast ha) hh

theorem potential_antitone (Q : ℕ → ℤ) (d z w a : ℕ)
    (hz : 1 < z) (hzw : z ≤ w)
    (hq : ∀ i, fdiff (d + 1) Q i = 0) (hpos : ∀ n, a ≤ n → 0 ≤ Q n) :
    potential Q d w a ≤ potential Q d z a := by
  apply (Rat.cast_le (K := ℝ)).mp
  refine hasSum_le ?_ (potential_hasSum Q d w a (lt_of_lt_of_le hz hzw) hq hpos)
    (potential_hasSum Q d z a hz hq hpos)
  intro j
  have hz' : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  exact div_le_div_of_nonneg_left (by exact_mod_cast hpos (a + j) (Nat.le_add_right _ _)) (by positivity)
    (pow_le_pow_left₀ hz'.le (by exact_mod_cast hzw) _)

/-- A boundary estimate retaining the first omitted fixed-width continuation. -/
theorem seam_bound_aux (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ) (h : ℕ)
    (hb : 1 < b) (hh : 0 < h) (hq : ∀ i, fdiff (d + 1) Q i = 0)
    (hpos : ∀ n, A h ≤ n → 0 ≤ Q n) :
    seam Q d b A h ≤ ((1 : ℚ) / b - 1) *
      ((Q (A h) : ℚ) + potential Q d (b ^ h) (A h + 1)) / (b : ℚ) ^ h := by
  have hz : 1 < b ^ h := one_lt_pow₀ hb hh.ne'
  have hw : 1 < b ^ (h + 1) := one_lt_pow₀ hb (Nat.succ_ne_zero h)
  have hb' : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have hzw := (pow_right_strictMono₀ hb).monotone (Nat.le_succ h)
  have ha := potential_antitone Q d (b ^ h) (b ^ (h + 1)) (A h + 1) hz hzw hq
    (fun n hn => hpos n (le_trans (Nat.le_succ _) hn))
  have hs := potential_step Q d (b ^ h) (A h) hz (hq _)
  have ht := potential_step Q d (b ^ (h + 1)) (A h) hw (hq _)
  rw [Nat.cast_pow] at hs
  rw [Nat.cast_pow, pow_succ] at ht
  rw [seam, ← hs, mul_left_comm, mul_div_cancel_left₀ _ (pow_ne_zero _ hb'.ne')]
  rw [div_sub_one hb'.ne', div_mul_eq_mul_div, le_div_iff₀ hb']
  have hzz : (0 : ℚ) < (b : ℚ) ^ h := by positivity
  apply le_of_mul_le_mul_left _ hzz
  linear_combination ht - hs + ha

/-- No numerical margin is needed. This holds at every positive width, even for
an empty block, whenever the new boundary has reached the prescribed threshold. -/
theorem seam_bound (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ) (h : ℕ)
    (hb : 1 < b) (hh : 0 < h) (hq : ∀ i, fdiff (d + 1) Q i = 0)
    (hpos : ∀ n, A h ≤ n → 0 ≤ Q n) (hA : (b : ℤ) ^ h ≤ Q (A h)) :
    seam Q d b A h ≤ (1 : ℚ) / b - 1 := by
  have hb' : (1 : ℚ) < b := by exact_mod_cast hb
  have hn : (1 : ℚ) / b - 1 < 0 := sub_neg.mpr ((div_lt_one (by positivity : (0 : ℚ) < b)).mpr hb')
  have hz : 1 < b ^ h := one_lt_pow₀ hb hh.ne'
  have hu := potential_nonneg Q d (b ^ h) (A h + 1) hz hq
    (fun n hn => hpos n (le_trans (Nat.le_succ _) hn))
  apply (seam_bound_aux Q d b A h hb hh hq hpos).trans
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < (b : ℚ) ^ h)]
  apply mul_le_mul_of_nonpos_left _ hn.le
  exact le_add_of_le_of_nonneg (by exact_mod_cast hA) hu

theorem seam_lt_bound (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ) (h : ℕ)
    (hb : 1 < b) (hh : 0 < h) (hq : ∀ i, fdiff (d + 1) Q i = 0)
    (hpos : ∀ n, A h ≤ n → 0 ≤ Q n) (hA : (b : ℤ) ^ h ≤ Q (A h)) (hnxt : 0 < Q (A h + 1)) :
    seam Q d b A h < (1 : ℚ) / b - 1 := by
  have hb' : (1 : ℚ) < b := by exact_mod_cast hb
  have hn : (1 : ℚ) / b - 1 < 0 := sub_neg.mpr ((div_lt_one (by positivity : (0 : ℚ) < b)).mpr hb')
  have hz : 1 < b ^ h := one_lt_pow₀ hb hh.ne'
  have hu := potential_pos Q d (b ^ h) (A h + 1) hz hq
    (fun n hn => hpos n (le_trans (Nat.le_succ _) hn)) hnxt
  apply lt_of_le_of_lt (seam_bound_aux Q d b A h hb hh hq hpos)
  rw [div_lt_iff₀ (by positivity : (0 : ℚ) < (b : ℚ) ^ h)]
  apply mul_lt_mul_of_neg_left _ hn
  exact lt_add_of_le_of_pos (by exact_mod_cast hA) hu

theorem seam_neg (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ) (h : ℕ)
    (hb : 1 < b) (hh : 0 < h) (hq : ∀ i, fdiff (d + 1) Q i = 0)
    (hpos : ∀ n, A h ≤ n → 0 ≤ Q n) (hA : (b : ℤ) ^ h ≤ Q (A h)) :
    seam Q d b A h < 0 := by
  have hb' : (1 : ℚ) < b := by exact_mod_cast hb
  exact lt_of_le_of_lt (seam_bound Q d b A h hb hh hq hpos hA)
    (sub_neg.mpr ((div_lt_one (by positivity : (0 : ℚ) < b)).mpr hb'))

/-- The residual continuation is paid for by the very last seam. No estimates on
the asymptotic growth of the calendar are required for this inequality. -/
theorem potential_le_neg_seam (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ) (h : ℕ)
    (hb : 1 < b) (hh : 0 < h) (hq : ∀ i, fdiff (d + 1) Q i = 0) (hpos : ∀ n, A h ≤ n → 0 ≤ Q n) :
    potential Q d (b ^ (h + 1)) (A h) ≤ -seam Q d b A h := by
  have hz : 1 < b ^ h := one_lt_pow₀ hb hh.ne'
  have hb' : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb₂ : (2 : ℚ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
  have hs := potential_step Q d (b ^ h) (A h) hz (hq _)
  rw [Nat.cast_pow] at hs
  have he := seam_bound_aux Q d b A h hb hh hq hpos
  rw [← hs, mul_left_comm, mul_div_cancel_left₀ _ (pow_ne_zero _ hb'.ne')] at he
  have hn : (1 : ℚ) / b - 1 ≤ 1 / 2 - 1 :=
    sub_le_sub_right (div_le_div_of_nonneg_left zero_le_one (by norm_num) hb₂) 1
  have hu := he.trans (mul_le_mul_of_nonneg_right hn (potential_nonneg Q d _ _ hz hq hpos))
  unfold seam at hu ⊢
  linarith

theorem block_nonneg (Q : ℕ → ℤ) (z a m : ℕ) (hpos : ∀ n, a ≤ n → 0 ≤ Q n) :
    0 ≤ block Q z a m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact add_nonneg (mul_nonneg (by positivity) ih) (hpos _ (Nat.le_add_right _ _))

theorem prefixVal_nonneg (Q : ℕ → ℤ) (b : ℕ) (A : ℕ → ℕ) (H : ℕ) (hA : Monotone A)
    (hpos : ∀ n, A 0 ≤ n → 0 ≤ Q n) :
    0 ≤ prefixVal Q b A H := by
  induction H with
  | zero => exact le_rfl
  | succ H ih =>
    exact add_nonneg (mul_nonneg (by positivity) ih) (block_nonneg Q _ _ _
      (fun n hn => hpos n (le_trans (hA (Nat.zero_le H)) hn)))

/-- The correction indexed by `j` occurs after width `j + 1`. -/
noncomputable def seamTerm (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ) (j : ℕ) : ℝ :=
  (seam Q d b A (j + 1) : ℝ) / (b : ℝ) ^ position A (j + 1)

/-- Exact partial-sum formula in the reals. -/
theorem finite_seam_real (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ) (H : ℕ)
    (hb : 1 < b) (hA : Monotone A) (hq : ∀ n, fdiff (d + 1) Q n = 0) :
    (potential Q d b (A 0) : ℝ) + (∑ j ∈ range H, seamTerm Q d b A j) =
    ((prefixVal Q b A H : ℝ) + (potential Q d (b ^ (H + 1)) (A H) : ℝ)) /
      (b : ℝ) ^ position A H := by
  have hs := congrArg (fun x : ℚ => (x : ℝ)) (finite_seam Q d b A H hb hA hq)
  simpa only [seamTerm, Rat.cast_add, Rat.cast_sum, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_pow, Rat.cast_natCast] using hs

/-- All corrections have the same sign. Their absolute sum is bounded by the
initial potential because each finite prefix with its continuation is nonnegative. -/
theorem seam_summable (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ)
    (hb : 1 < b) (hA : Monotone A) (hq : ∀ n, fdiff (d + 1) Q n = 0) (hpos : ∀ n, A 0 ≤ n → 0 ≤ Q n) :
    Summable (seamTerm Q d b A) := by
  have hz (j : ℕ) : 1 < b ^ (j + 1) := one_lt_pow₀ hb (Nat.succ_ne_zero j)
  have hneg (j : ℕ) : 0 ≤ -seamTerm Q d b A j := by
    apply neg_nonneg.mpr
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply Rat.cast_nonpos.mpr
    exact sub_nonpos.mpr (potential_antitone Q d _ _ _ (hz j)
      ((pow_right_strictMono₀ hb).monotone (Nat.le_succ (j + 1))) hq
        (fun n hn => hpos n (le_trans (hA (Nat.zero_le (j + 1))) hn)))
  have hs : Summable (fun j => -seamTerm Q d b A j) := by
    apply summable_of_sum_range_le (c := (potential Q d b (A 0) : ℝ)) hneg
    intro H
    rw [sum_neg_distrib, neg_le_iff_add_nonneg, finite_seam_real Q d b A H hb hA hq]
    exact div_nonneg (add_nonneg (by exact_mod_cast prefixVal_nonneg Q b A H hA hpos)
      (Rat.cast_nonneg.mpr (potential_nonneg Q d _ _ (hz H) hq
        (fun n hn => hpos n (le_trans (hA (Nat.zero_le H)) hn))))) (by positivity)
  simpa only [neg_neg] using hs.neg

/-- The last continuation divided by the accumulated scale tends to zero. -/
theorem continuation_tendsto (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ)
    (hb : 1 < b) (hA : Monotone A) (hq : ∀ n, fdiff (d + 1) Q n = 0) (hpos : ∀ n, A 0 ≤ n → 0 ≤ Q n) :
    Tendsto (fun H => (potential Q d (b ^ (H + 1)) (A H) : ℝ) /
      (b : ℝ) ^ position A H) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (seam_summable Q d b A hb hA hq hpos).neg.tendsto_atTop_zero ?_ ?_
  · intro j
    exact div_nonneg (Rat.cast_nonneg.mpr (potential_nonneg Q d _ _
      (one_lt_pow₀ hb (Nat.succ_ne_zero (j + 1))) hq
        (fun n hn => hpos n (le_trans (hA (Nat.zero_le (j + 1))) hn)))) (by positivity)
  · intro j
    dsimp only [seamTerm]
    rw [← neg_div, ← Rat.cast_neg]
    exact div_le_div_of_nonneg_right (Rat.cast_le.mpr
      (potential_le_neg_seam Q d b A (j + 1) hb (Nat.succ_pos j) hq
        (fun n hn => hpos n (le_trans (hA (Nat.zero_le (j + 1))) hn)))) (by positivity)

/-- Infinite seam identity. The limit on the left uses actual integer prefixes,
with empty blocks allowed and no asymptotic hypothesis on `A`. -/
theorem infinite_seam (Q : ℕ → ℤ) (d b : ℕ) (A : ℕ → ℕ)
    (hb : 1 < b) (hA : Monotone A) (hq : ∀ n, fdiff (d + 1) Q n = 0) (hpos : ∀ n, A 0 ≤ n → 0 ≤ Q n) :
    Tendsto (fun H => (prefixVal Q b A H : ℝ) / (b : ℝ) ^ position A H) atTop
      (𝓝 ((potential Q d b (A 0) : ℝ) + ∑' j, seamTerm Q d b A j)) := by
  have ht := ((seam_summable Q d b A hb hA hq hpos).hasSum.tendsto_sum_nat.const_add
    (potential Q d b (A 0) : ℝ)).sub (continuation_tendsto Q d b A hb hA hq hpos)
  rw [sub_zero] at ht
  refine ht.congr (fun H => ?_)
  rw [finite_seam_real Q d b A H hb hA hq, add_div, add_sub_cancel_right]

end PolySeam

#print axioms PolySeam.potential_step
#print axioms PolySeam.potential_den
#print axioms PolySeam.potential_block
#print axioms PolySeam.potential_block_sum
#print axioms PolySeam.finite_seam
#print axioms PolySeam.finite_seam_den
#print axioms PolySeam.fdiff_poly_zero
#print axioms PolySeam.potential_hasSum
#print axioms PolySeam.seam_lt_bound
#print axioms PolySeam.infinite_seam
