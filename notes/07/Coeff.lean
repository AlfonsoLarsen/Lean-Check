module
public import Mathlib
public import Core

@[expose] public section


/-! Explicit potentials for the concatenations of integers and squares. -/

open Finset Digital.Blocks
noncomputable section
namespace Seam

def start (m : ℕ) := threshold 10 (m+1) (by omega)
def factor2 (m n : ℕ) : ℕ := if m = 0 then 1 else 2*n+1
def factor3 (m : ℕ) : ℕ := if m = 0 then 0 else 2
def radix (h : ℕ) : ℚ := 10^(h+1)-1

/-- Tail of the artificial fixed-width expansion starting at n. -/
def pot (m h n : ℕ) : ℚ :=
  (n:ℚ)^(m+1) / radix h +
  (factor2 m n:ℚ) / radix h^2 +
  (factor3 m:ℚ) / radix h^3

/-- Index zero is the initial potential. Each later index replaces the
old width with the new width at the same starting integer. -/
def coeff (m : ℕ) : ℕ → ℝ
  | 0 => (pot m 0 (start m 0) : ℝ)
  | h+1 => ((pot m (h+1) (start m (h+1)) - pot m h (start m (h+1)) : ℚ) : ℝ)

private theorem radix_ge (h : ℕ) : 9 ≤ radix h := by
  have h10 : (10:ℚ)^1 ≤ 10^(h+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold radix
  linarith

private theorem radix_pos (h : ℕ) : 0 < radix h := by linarith [radix_ge h]

private theorem pot_step (m : ℕ) (hm : m ≤ 1) (h n : ℕ) :
    pot m h n * (10:ℚ)^(h+1) = (n:ℚ)^(m+1) + pot m h (n+1) := by
  have hp : (10:ℚ)^(h+1) - 1 ≠ 0 := (radix_pos h).ne'
  interval_cases m <;> simp [pot, radix, factor2, factor3] <;> field_simp <;> ring

private theorem pot_decr (m h n : ℕ) (hn : 0 < n) :
    pot m (h+1) n < pot m h n := by
  have hp := radix_pos h
  have hs : radix h < radix (h+1) := by
    unfold radix
    exact sub_lt_sub_right (pow_right_strictMono₀ (by norm_num : (1:ℚ) < 10)
      (show h+1 < h+1+1 by omega)) 1
  unfold pot
  refine add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le ?_ ?_) ?_
  · exact div_lt_div_of_pos_left (by positivity) hp hs
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hp.le hs.le _)
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hp.le hs.le _)

theorem coeff_good (m : ℕ) (_hm : m ≤ 1) (h : ℕ) (hh : 0 < h) : coeff m h < 0 := by
  cases h with
  | zero => omega
  | succ h =>
    have hneg := sub_neg.mpr (pot_decr m h (start m (h+1))
      (threshold_pos 10 (m+1) (by decide) (by omega) _))
    rw [coeff]
    exact_mod_cast hneg

private theorem start_bound (m k : ℕ) (hm : m ≤ 1) :
    start m k ^ (m+1) ≤ 4 * 10^k := by
  by_cases hsmall : start m k ≤ 1
  · have h := Nat.pow_le_pow_left hsmall (m+1)
    rw [one_pow] at h
    exact h.trans (Nat.succ_le_of_lt (by positivity))
  have hlt : (start m k - 1)^(m+1) < 10^k := by
    rw [← not_le, ← threshold_le_iff 10 (m+1) (by omega)]
    change ¬ start m k ≤ start m k - 1
    omega
  calc
    start m k ^ (m+1) ≤ (2 * (start m k - 1))^(m+1) :=
      Nat.pow_le_pow_left (by omega) _
    _ = (2:ℕ)^(m+1) * (start m k - 1)^(m+1) := mul_pow _ _ _
    _ ≤ 4 * 10^k := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : m+1 ≤ 2)) hlt.le

private theorem pot_bound (m : ℕ) (hm : m ≤ 1) (h k : ℕ) (hk : k ≤ h+1) :
    0 ≤ pot m h (start m k) ∧ pot m h (start m k) ≤ 100 := by
  have h9 := radix_ge h
  have hp := radix_pos h
  have h0 : start m k ^ (m+1) ≤ 4 * 10^(h+1) := (start_bound m k hm).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk))
  have h1 : (start m k : ℚ) ^ (m+1) ≤ 4 * (10:ℚ)^(h+1) := by exact_mod_cast h0
  have h2 : (factor2 m (start m k) : ℚ) ≤ 8 * (10:ℚ)^(h+1) + 1 := by
    have h2' : factor2 m (start m k) ≤ 8 * 10^(h+1) + 1 := by
      have hn := (Nat.le_pow (a := start m k) (by omega : 0 < m+1)).trans h0
      unfold factor2
      split <;> omega
    exact_mod_cast h2'
  have h3 : (factor3 m : ℚ) ≤ 2 := by
    unfold factor3
    split <;> norm_num
  have h4 : (10:ℚ)^(h+1) = radix h + 1 := by simp [radix]
  have h5 : radix h ≤ radix h^2 := by nlinarith
  have h6 : radix h ≤ radix h^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ radix h)
      (by decide : 1 ≤ 3)
  unfold pot
  constructor
  · positivity
  have ha : (start m k:ℚ)^(m+1) / radix h ≤ 10 :=
    (div_le_iff₀ hp).mpr (by linarith)
  have hb : (factor2 m (start m k):ℚ) / radix h^2 ≤ 20 :=
    (div_le_iff₀ (pow_pos hp 2)).mpr (by linarith)
  have hc : (factor3 m:ℚ) / radix h^3 ≤ 10 :=
    (div_le_iff₀ (pow_pos hp 3)).mpr (by linarith)
  linarith

theorem coeff_bound (m : ℕ) (hm : m ≤ 1) (h : ℕ) : |coeff m h| ≤ 100 := by
  cases h with
  | zero =>
    rw [coeff]
    have hp := pot_bound m hm 0 0 (by omega)
    have hq : |pot m 0 (start m 0)| ≤ 100 := by rw [abs_of_nonneg hp.1]; exact hp.2
    exact_mod_cast hq
  | succ h =>
    rw [coeff]
    have ha := pot_bound m hm (h+1) (h+1) (by omega)
    have hb := pot_bound m hm h (h+1) (by omega)
    have hq : |pot m (h+1) (start m (h+1)) - pot m h (start m (h+1))| ≤ 100 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact_mod_cast hq

private theorem pot_den (m h n N : ℕ) (hh : h < 4*N+2) :
    ∃ a : ℤ, pot m h n * (rowDen N:ℚ) = (a:ℚ) := by
  let d : ℕ := 10^(h+1)-1
  have hd : (d:ℚ) = radix h := by
    dsimp [d]
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
    norm_num [radix]
  have hdvd : d^3 ∣ rowDen N :=
    Finset.dvd_prod_of_mem (fun j : ℕ => (10^(j+1)-1 : ℕ)^3)
      (mem_range.mpr hh)
  obtain ⟨q,hq⟩ := hdvd
  refine ⟨((n:ℤ)^(m+1) * (d:ℤ)^2 + (factor2 m n:ℤ) * d + (factor3 m:ℤ)) * q, ?_⟩
  rw [hq]
  unfold pot
  push_cast
  rw [hd]
  have hp := (radix_pos h).ne'
  field_simp

private theorem positive_rowDen (N : ℕ) : 0 < (rowDen N:ℚ) := by
  have hr : 0 < rowDen N := by
    unfold rowDen
    apply Finset.prod_pos
    intro h _
    exact pow_pos (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < (10:ℕ))
      (Nat.succ_ne_zero h))) _
  exact_mod_cast hr

theorem coeff_den (m : ℕ) (_hm : m ≤ 1) (N : ℕ) (h : Ix N) :
    ∃ a : ℤ, coeff m h.val = (a:ℝ) / rowDen N := by
  obtain ⟨h,hh⟩ := h
  change ∃ a : ℤ, coeff m h = (a:ℝ) / rowDen N
  have hp := positive_rowDen N
  cases h with
  | zero =>
    obtain ⟨a,ha⟩ := pot_den m 0 (start m 0) N (by omega)
    refine ⟨a, ?_⟩
    rw [coeff]
    exact_mod_cast (eq_div_iff hp.ne').mpr ha
  | succ h =>
    obtain ⟨a,ha⟩ := pot_den m (h+1) (start m (h+1)) N (by omega)
    obtain ⟨b,hb⟩ := pot_den m h (start m (h+1)) N (by omega)
    have he : (pot m (h+1) (start m (h+1)) - pot m h (start m (h+1))) *
        (rowDen N:ℚ) = ((a - b : ℤ) : ℚ) := by rw [sub_mul, ha, hb, Int.cast_sub]
    refine ⟨a-b, ?_⟩
    rw [coeff]
    exact_mod_cast (eq_div_iff hp.ne').mpr he

theorem prefix_error (m : ℕ) (hm : m ≤ 1) (k : ℕ) :
    |(Digital.Blocks.blockPrefix (fun n => (n:ℚ)^(m+1))
       (Digital.Blocks.threshold 10 (m+1) (by omega)) 10 k : ℝ) -
       (∑ h ∈ Finset.range (k+1), coeff m h / (10:ℝ)^len m h)| ≤ 100 / (10:ℝ)^len m k := by
  have he := prefix_eq (fun n => (n:ℚ)^(m+1)) (start m) 10 k
    (threshold_mono 10 (m+1) (by decide) (by omega)) (by norm_num) (pot m) (pot_step m hm)
  have hp := pot_bound m hm k k (by omega)
  have hp0 : 0 ≤ (pot m k (start m k) : ℝ) := by exact_mod_cast hp.1
  have hp1 : (pot m k (start m k) : ℝ) ≤ 100 := by exact_mod_cast hp.2
  change |(blockPrefix (fun n => (n:ℚ)^(m+1)) (start m) 10 k : ℝ) - _| ≤ _
  rw [he, Finset.sum_range_succ']
  have hzero : len m 0 = 0 := by simp [len, width]
  simp only [coeff, hzero, pow_zero, div_one, Rat.cast_sub, Rat.cast_add,
    Rat.cast_div, Rat.cast_pow, Rat.cast_sum, Rat.cast_ofNat]
  have hl (i : ℕ) : width (start m) i = len m i := rfl
  simp only [hl]
  rw [add_comm (↑(pot m 0 (start m 0)) : ℝ)]
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right hp1 (by positivity)

end Seam
