module
public import Mathlib

@[expose] public section

/-! # Algebraic independence of Champernowne, Besicovitch and Liouville -/

section SourceBlocks
/-! Exact finite identities for block lengths and Champernowne sums. -/

namespace Digital.Blocks

open Finset

/-- Total number of digits, with the block of width `j+1` comprising
    the integers from `a j` inclusive to `a (j+1)` exclusive. -/
def width (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ range k, (j+1) * (a (j+1) - a j)

theorem width_succ (a : ℕ → ℕ) (k : ℕ) :
    width a (k+1) = width a k + (k+1) * (a (k+1) - a k) := by
  exact sum_range_succ _ k

theorem width_add_sum (a : ℕ → ℕ) (ha : Monotone a) (k : ℕ) :
    width a k + ∑ j ∈ range k, a j = k * a k := by
  induction k with
  | zero => simp [width]
  | succ k ih =>
    have hm : (k+1) * a k ≤ (k+1) * a (k+1) :=
      Nat.mul_le_mul_left _ (ha (Nat.le_succ k))
    rw [width_succ, sum_range_succ, Nat.mul_sub]
    rw [Nat.succ_mul, Nat.succ_mul] at hm
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

theorem width_eq (a : ℕ → ℕ) (ha : Monotone a) (k : ℕ) :
    width a k = k * a k - ∑ j ∈ range k, a j := by
  have h := width_add_sum a ha k
  omega

/-- Arithmetic potential for radix B starting at N. -/
def S (B N : ℚ) : ℚ := N / (B-1) + 1 / (B-1)^2

theorem S_step (B N : ℚ) (hB : 1 < B) :
    S B N * B = N + S B (N+1) := by
  have h : B - 1 ≠ 0 := by linarith
  unfold S
  field_simp
  ring

theorem S_block (B N : ℚ) (hB : 1 < B) (m : ℕ) :
    (∑ j ∈ range m, (N+j) / B^(j+1)) =
        S B N - S B (N+m) / B^m := by
  have h : B ≠ 0 := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ, Nat.cast_succ, ← add_assoc N (m : ℚ) 1]
    have hs := S_step B (N+m) hB
    field_simp
    linear_combination -hs


/-- A single finite block, for any rational-valued sequence with a potential. -/
theorem block (f A : ℕ → ℚ) (B : ℚ) (hB : B ≠ 0)
    (hA : ∀ n, A n * B = f n + A (n+1)) (N m : ℕ) :
    (∑ j ∈ range m, f (N+j) / B^(j+1)) =
        A N - A (N+m) / B^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ, ← Nat.add_assoc N m 1]
    have hs := hA (N+m)
    field_simp
    linear_combination -hs

def blockPrefix (f : ℕ → ℚ) (a : ℕ → ℕ) (b : ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ range k,
    (∑ i ∈ range (a (j+1) - a j), f (a j+i) / (b^(j+1))^(i+1)) / b^(width a j)

theorem prefix_eq (f : ℕ → ℚ) (a : ℕ → ℕ) (b : ℚ) (k : ℕ)
    (ha : Monotone a) (hb : b ≠ 0) (A : ℕ → ℕ → ℚ)
    (hA : ∀ j n, A j n * b^(j+1) = f n + A j (n+1)) :
    blockPrefix f a b k = A 0 (a 0) +
      (∑ j ∈ range k, (A (j+1) (a (j+1)) - A j (a (j+1))) / b^(width a (j+1)))
        - A k (a k) / b^(width a k) := by
  induction k with
  | zero => simp [blockPrefix, width]
  | succ k ih =>
    unfold blockPrefix at *
    rw [sum_range_succ, ih, sum_range_succ]
    rw [block f (A k) (b^(k+1)) (pow_ne_zero _ hb) (hA k),
        Nat.add_sub_of_le (ha (Nat.le_succ k)), width_succ, pow_add b (width a k), pow_mul]
    ring

theorem champernowne_prefix (a : ℕ → ℕ) (b : ℚ) (k : ℕ)
    (ha : Monotone a) (hb : 1 < b) :
    blockPrefix (fun n => n) a b k = S b (a 0) +
      (∑ j ∈ range k, (S (b^(j+2)) (a (j+1)) - S (b^(j+1)) (a (j+1))) /
        b^(width a (j+1))) - S (b^(k+1)) (a k) / b^(width a k) := by
  have hA : ∀ j n : ℕ, S (b^(j+1)) n * b^(j+1) =
      n + S (b^(j+1)) ((n+1 : ℕ) : ℚ) := by
    intro j n
    rw [Nat.cast_succ]
    exact S_step _ _ (one_lt_pow₀ hb (Nat.succ_ne_zero j))
  have hz : b ≠ 0 := by linarith
  simpa only [zero_add, pow_one] using
    prefix_eq (fun n => n) a b k ha hz (fun j n => S (b^(j+1)) n) hA

/-- Binomial induction gives a positive potential, strictly decreasing in the radix. -/
theorem power_potential (m : ℕ) :
    ∃ A : ℚ → ℕ → ℚ,
      (∀ B : ℚ, 1 < B → ∀ n, A B n * B = (n : ℚ)^m + A B (n+1)) ∧
      (∀ B : ℚ, 1 < B → ∀ n : ℕ, 0 < n → 0 < A B n) ∧
      (∀ B D : ℚ, 1 < B → B < D → ∀ n : ℕ, 0 < n → A D n < A B n) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    choose! A hA using ih
    let T := fun (B : ℚ) (n : ℕ) => ∑ j ∈ range m, A j B n * (m.choose j : ℚ)
    have hT : ∀ B : ℚ, 1 < B → ∀ n : ℕ, 0 < n → 0 < (n : ℚ)^m + T B n := by
      intro B hB n hn
      refine add_pos_of_pos_of_nonneg (by positivity) (sum_nonneg ?_)
      intro j hj
      exact mul_nonneg ((hA j (mem_range.mp hj)).2.1 B hB n hn).le (by positivity)
    refine ⟨fun B n => ((n : ℚ)^m + T B n) / (B-1), ?_, ?_, ?_⟩
    · intro B hB n
      have ht : T B n * B - T B (n+1) = ((n+1 : ℕ) : ℚ)^m - (n : ℚ)^m := by
        simp only [T, sum_mul, ← sum_sub_distrib]
        rw [Nat.cast_succ, add_pow, sum_range_succ]
        simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
        refine sum_congr rfl ?_
        intro j hj
        have hs := (hA j (mem_range.mp hj)).1 B hB n
        linear_combination (m.choose j : ℚ) * hs
      have hn : B - 1 ≠ 0 := by linarith
      field_simp
      linear_combination ht
    · intro B hB n hn
      exact div_pos (hT B hB n hn) (sub_pos.mpr hB)
    · intro B D hB hBD n hn
      have hlt : T D n ≤ T B n := by
        refine sum_le_sum ?_
        intro j hj
        exact mul_le_mul_of_nonneg_right
          ((hA j (mem_range.mp hj)).2.2 B D hB hBD n hn).le (by positivity)
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right (add_le_add_right hlt _) (by linarith))
        (div_lt_div_of_pos_left (hT B hB n hn) (sub_pos.mpr hB) (by linarith))

/-- First index whose m-th power reaches b^k. -/
def threshold (b m : ℕ) (hm : 0 < m) (k : ℕ) : ℕ :=
  Nat.find (show ∃ n : ℕ, b^k ≤ n^m from ⟨b^k, Nat.le_pow hm⟩)

theorem threshold_le_iff (b m : ℕ) (hm : 0 < m) (k n : ℕ) :
    threshold b m hm k ≤ n ↔ b^k ≤ n^m := by
  constructor
  · intro h
    exact (Nat.find_spec (show ∃ n : ℕ, b^k ≤ n^m from ⟨b^k, Nat.le_pow hm⟩)).trans
      (Nat.pow_le_pow_left h _)
  · exact Nat.find_min' (show ∃ n : ℕ, b^k ≤ n^m from ⟨b^k, Nat.le_pow hm⟩)

theorem threshold_mono (b m : ℕ) (hb : 1 < b) (hm : 0 < m) :
    Monotone (threshold b m hm) := by
  intro k l hkl
  rw [threshold_le_iff]
  exact (Nat.pow_le_pow_right (by omega : 0 < b) hkl).trans
    ((threshold_le_iff b m hm l _).mp le_rfl)

theorem threshold_pos (b m : ℕ) (hb : 1 < b) (hm : 0 < m) (k : ℕ) :
    0 < threshold b m hm k := by
  rw [← not_le, threshold_le_iff, zero_pow hm.ne']
  exact not_le_of_gt (pow_pos (by omega) k)

/-- Finite prefix formula with strictly negative correction at every boundary. -/
theorem powers_prefix (b m : ℕ) (hb : 1 < b) (hm : 0 < m) :
    let a := threshold b m hm
    ∃ A : ℕ → ℕ → ℚ,
      (∀ j n, A j n * (b : ℚ)^(j+1) = (n : ℚ)^m + A j (n+1)) ∧
      (∀ j, A (j+1) (a (j+1)) - A j (a (j+1)) < 0) ∧
      ∀ k, blockPrefix (fun n => (n : ℚ)^m) a b k = A 0 (a 0) +
        (∑ j ∈ range k, (A (j+1) (a (j+1)) - A j (a (j+1))) / (b : ℚ)^(width a (j+1)))
          - A k (a k) / (b : ℚ)^(width a k) := by
  intro a
  obtain ⟨S', hs, _, hd⟩ := power_potential m
  have h : 1 < (b : ℚ) := by exact_mod_cast hb
  let A := fun j => S' ((b : ℚ)^(j+1))
  have hA : ∀ j n, A j n * (b : ℚ)^(j+1) = (n : ℚ)^m + A j (n+1) :=
    fun j => hs _ (one_lt_pow₀ h (Nat.succ_ne_zero j))
  refine ⟨A, hA, ?_, fun k => prefix_eq _ a b k (threshold_mono b m hb hm) (by linarith) A hA⟩
  intro j
  exact sub_neg.mpr (hd _ _ (one_lt_pow₀ h (Nat.succ_ne_zero j))
    (pow_right_strictMono₀ h (Nat.lt_succ_self (j+1))) _ (threshold_pos b m hb hm _))

end Digital.Blocks


#print axioms Digital.Blocks.width_eq
#print axioms Digital.Blocks.S_block
#print axioms Digital.Blocks.prefix_eq
#print axioms Digital.Blocks.champernowne_prefix


#print axioms Digital.Blocks.powers_prefix
#print axioms Digital.Blocks.threshold_le_iff
#print axioms Digital.Blocks.power_potential
end SourceBlocks


section SourceCore
open Filter Topology Finset
noncomputable section
namespace Seam
open Digital.Blocks
def scale (N : ℕ) : ℕ := N * 10^N
def len (m h : ℕ) : ℕ := width (threshold 10 (m+1) (by omega)) h
def decimal (m : ℕ) : ℝ :=
  limUnder atTop (fun k : ℕ => (blockPrefix (fun n => (n:ℚ)^(m+1))
    (threshold 10 (m+1) (by omega)) 10 k : ℝ))
def atCut (u : ℕ → ℝ) (m N : ℕ) : ℝ :=
  ∑ h : Fin (4*N+1), u h.val / (10:ℝ)^len m h.val
def rowDen (N : ℕ) : ℕ := ∏ j ∈ range (4*N+2), (10^(j+1)-1 : ℕ)^3
def Small (f : ℕ → ℝ) : Prop :=
  ∀ M : ℕ, ∀ᶠ N : ℕ in atTop, |f N| ≤ 1 / (10:ℝ)^(M * scale N)
abbrev Ix (N : ℕ) := Fin (4*N+1)
def degree (p : ℕ × ℕ) := p.1 + p.2
def Before (p t : ℕ × ℕ) : Prop := Prod.Lex (· < ·) (· ≤ ·) (p.2,p.1) (t.2,t.1)
abbrev Word (N : ℕ) (p : ℕ × ℕ) := (Fin p.1 → Ix N) × (Fin p.2 → Ix N)
def expo {N : ℕ} {p : ℕ × ℕ} (w : Word N p) : ℕ :=
  (∑ i, len 0 (w.1 i).val) + (∑ i, len 1 (w.2 i).val)
def target (N : ℕ) (t : ℕ × ℕ) : ℕ :=
  (∑ i : Fin t.1, len 0 (N+i.val)) + (∑ i : Fin t.2, len 1 (2*(N+i.val)+1))
end Seam
end
end SourceCore


section SourceCoeff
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
end
end SourceCoeff


section SourceBudget
/-! The logarithmic cost of clearing the denominators is quadratic in N.
The number of expanded words has fixed polynomial degree. -/
noncomputable section
open Filter Topology Finset
namespace Seam
abbrev Words (s : Finset (ℕ × ℕ)) (N : ℕ) := Σ r : ↥s, Word N r.val
def cost (s d H N : ℕ) : ℕ :=
  1 + 4*s*H*100^d + (4*N+1)*d + (4*N+2)*3*(4*N+2)*d

theorem common_pos (N : ℕ) : 0 < rowDen N := by
  unfold rowDen
  refine Finset.prod_pos ?_
  intro i _
  exact pow_pos (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < (10:ℕ)) (by omega))) _

theorem den_log (N d : ℕ) :
    rowDen N ^ d ≤ 10^((4*N+2)*3*(4*N+2)*d) := by
  rw [pow_mul (10 : ℕ) _ d]
  apply Nat.pow_le_pow_left
  unfold rowDen
  have h := prod_le_pow_card (range (4*N+2)) (fun j => (10^(j+1)-1 : ℕ)^3)
    (10^((4*N+2)*3)) (by
      intro i hi
      rw [pow_mul]
      exact Nat.pow_le_pow_left ((Nat.sub_le _ _).trans
        (Nat.pow_le_pow_right (by decide) (mem_range.mp hi))) _)
  rwa [card_range, ← pow_mul] at h

theorem nwords (s : Finset (ℕ × ℕ)) (N d : ℕ) (hd : ∀ r ∈ s, degree r ≤ d) :
    Fintype.card (Words s N) ≤ s.card * (4*N+1)^d := by
  unfold Words
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : ↥s, (4*N+1)^d := by
      refine Finset.sum_le_sum ?_
      intro r _
      simp only [Word, Ix, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (hd _ r.property)
    _ = _ := by simp

theorem cost_ok (s : Finset (ℕ × ℕ)) (N d H : ℕ) (hd : ∀ r ∈ s, degree r ≤ d) :
    4 * Fintype.card (Words s N) * (H * 100^d * rowDen N ^ d) <
        10 ^ cost s.card d H N := by
  have logbound (x : ℕ) : x < 10^x :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  calc
    _ ≤ 4 * (s.card * (4*N+1)^d) * (H * 100^d * rowDen N ^ d) := by
      gcongr
      exact nwords _ _ _ hd
    _ = (4*s.card*H*100^d) * (4*N+1)^d * rowDen N ^ d := by ring
    _ ≤ 10^(4*s.card*H*100^d) * (10^(4*N+1))^d * 10^((4*N+2)*3*(4*N+2)*d) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (logbound _).le
        (Nat.pow_le_pow_left (logbound _).le _)) (den_log _ _)
    _ < 10 ^ cost s.card d H N := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by unfold cost; omega)

theorem cost_small (s d H : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (cost s d H N : ℝ) < ε * (scale N : ℝ) := by
  let K : ℕ := 1 + 4*s*H*100^d + 113*d
  have h : Tendsto (fun n : ℕ => (K:ℝ) * ((n:ℝ)^2 / 10^n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<10)).const_mul (K:ℝ)
  filter_upwards [h.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with n hn h1
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at hn
  have hb : cost s d H n ≤ K * n^2 := by
    have h2 : 1 ≤ n^2 := by nlinarith
    have h3 : n ≤ n^2 := by nlinarith
    unfold K cost
    nlinarith [Nat.mul_le_mul_left (1+4*s*H*100^d) h2,
      Nat.mul_le_mul_left d h2, Nat.mul_le_mul_left d h3]
  refine lt_of_le_of_lt (Nat.cast_le.mpr hb) ?_
  rw [Nat.cast_mul, Nat.cast_pow]
  apply hn.trans_le
  exact mul_le_mul_of_nonneg_left (by
    unfold scale
    push_cast
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast h1)) hε.le

end Seam
end
end SourceBudget


section SourceExpand
/-! All the contributions of a bivariate integer polynomial evaluated
on two finite seam expansions. The scalar before each power of ten
is rational with a common denominator. -/
open Filter Topology Finset
noncomputable section
namespace Seam
def partialValue (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℤ) (N : ℕ) : ℝ :=
  ∑ r ∈ s, (p r : ℝ) * (atCut (coeff 0) 0 N ^ r.1 * atCut (coeff 1) 1 N ^ r.2)

def factor {N : ℕ} {r : ℕ × ℕ} (p : ℕ × ℕ → ℤ) (w : Word N r) : ℝ :=
  (p r : ℝ) * ((∏ i, coeff 0 (w.1 i).val) * (∏ i, coeff 1 (w.2 i).val))

theorem expansion (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℤ) (N : ℕ) :
    partialValue s p N = ∑ i : Words s N, factor p i.2 / (10:ℝ)^expo i.2 := by
  classical
  unfold partialValue
  rw [Fintype.sum_sigma, ← Finset.sum_attach]
  change (∑ r : ↥s, (p r.val : ℝ) * (atCut (coeff 0) 0 N ^ r.val.1 *
    atCut (coeff 1) 1 N ^ r.val.2)) = _
  refine sum_congr rfl ?_
  intro t _
  unfold atCut
  rw [Fintype.sum_pow, Fintype.sum_pow, Fintype.sum_mul_sum, Finset.mul_sum,
      Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro a _
  rw [Finset.mul_sum]
  refine sum_congr rfl ?_
  intro b _
  unfold factor expo
  simp only [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, pow_add, div_mul_div_comm,
    mul_div_assoc]

theorem factor_pos {N : ℕ} {r : ℕ × ℕ} (p : ℕ × ℕ → ℤ) (w : Word N r)
    (hp : 0 < p r * (-1 : ℤ)^(degree r))
    (h0 : ∀ i, 0 < (w.1 i).val) (h1 : ∀ i, 0 < (w.2 i).val) :
    0 < factor p w := by
  have hu : 0 < ∏ i, -coeff 0 (w.1 i).val :=
    prod_pos fun i _ => neg_pos.mpr (coeff_good 0 (by decide) _ (h0 i))
  have hv : 0 < ∏ i, -coeff 1 (w.2 i).val :=
    prod_pos fun i _ => neg_pos.mpr (coeff_good 1 (by decide) _ (h1 i))
  have hp' : 0 < (p r : ℝ) * (-1 : ℝ)^(degree r) := by exact_mod_cast hp
  convert mul_pos hp' (mul_pos hu hv) using 1
  unfold factor degree
  rw [Finset.prod_neg, Finset.prod_neg, card_univ, card_univ, Fintype.card_fin,
    Fintype.card_fin, pow_add]
  have h (k : ℕ) : (-1 : ℝ)^k * (-1:ℝ)^k = 1 := by rw [← mul_pow]; simp
  linear_combination
    -(p r:ℝ) * (∏ i, coeff 0 (w.1 i).val) * (∏ i, coeff 1 (w.2 i).val) *
      ((-1:ℝ)^r.2)^2 * h r.1 -
    (p r:ℝ) * (∏ i, coeff 0 (w.1 i).val) * (∏ i, coeff 1 (w.2 i).val) * h r.2

theorem factor_bound {N : ℕ} {r : ℕ × ℕ} (p : ℕ × ℕ → ℤ) (w : Word N r)
    {H d : ℕ} (hp : (p r).natAbs ≤ H) (hd : degree r ≤ d) :
    |factor p w| ≤ (H:ℝ) * 100^d := by
  have hp' : |(p r:ℝ)| ≤ (H:ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr hp
  have hprod (n m : ℕ) (hm : m ≤ 1) (f : Fin n → Ix N) :
      |∏ i, coeff m (f i).val| ≤ (100:ℝ)^n := by
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _ : Fin n, (100:ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => coeff_bound m hm _)
      _ = _ := by simp
  unfold factor
  rw [abs_mul, abs_mul]
  refine mul_le_mul hp' ?_ (by positivity) (by positivity)
  apply (mul_le_mul (hprod _ 0 (by decide) w.1) (hprod _ 1 (by decide) w.2)
    (by positivity) (by positivity)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hd

theorem factor_den {N : ℕ} {r : ℕ × ℕ} (p : ℕ × ℕ → ℤ) (w : Word N r)
    {d : ℕ} (hd : degree r ≤ d) :
    ∃ a : ℤ, (a:ℝ) = factor p w * (rowDen N : ℝ)^d := by
  have hp (m n : ℕ) (hm : m ≤ 1) (f : Fin n → Ix N) :
      ∃ z : ℤ, (z:ℝ) = (∏ i, coeff m (f i).val) * (rowDen N : ℝ)^n := by
    choose a ha using coeff_den m hm N
    refine ⟨∏ i, a (f i), ?_⟩
    have hq : (rowDen N : ℝ) ≠ 0 := by exact_mod_cast (common_pos N).ne'
    simp only [Int.cast_prod, ha, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [div_mul_cancel₀ _ (pow_ne_zero n hq)]
  obtain ⟨a,ha⟩ := hp 0 _ (by decide) w.1
  obtain ⟨b,hb⟩ := hp 1 _ (by decide) w.2
  refine ⟨p r * (a*b) * (rowDen N : ℤ)^(d-degree r), ?_⟩
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, ha, hb]
  unfold factor
  conv_rhs => rw [← Nat.add_sub_of_le hd, pow_add]
  unfold degree
  rw [pow_add]
  ring

end Seam
end
end SourceExpand


section SourceGap
/-!
# Arithmetic of two cuts around an isolated decimal position

Scaling by q · 10^f makes the earlier terms integer multiples of 10^g.
The central coefficient is positive, and the remaining terms together
have absolute value less than one half.
-/

open Finset
noncomputable section

namespace Seam

private lemma scaled_gap (m : ℤ) (g : ℕ) {u r : ℝ}
    (hu : 1 ≤ u) (hstep : 2 * u ≤ 10 ^ g) (hr : |r| ≤ 1 / 2) :
    1 / 2 ≤ |(m : ℝ) * 10 ^ g + u + r| := by
  have hu0 : 0 ≤ u := by linarith
  have hu' : u ≤ |(m : ℝ) * 10 ^ g + u| := by
    by_cases hz : m = 0
    · simp [hz, abs_of_nonneg hu0]
    have hm : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    have hm' : (10 : ℝ)^g ≤ |(m : ℝ) * 10 ^ g| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ g)]
      exact le_mul_of_one_le_left (by positivity) hm
    have ht := abs_add_le ((m : ℝ) * 10 ^ g + u) (-u)
    rw [add_neg_cancel_right, abs_neg, abs_of_nonneg hu0] at ht
    linarith
  have ht := abs_add_le ((m : ℝ) * 10 ^ g + u + r) (-r)
  rw [add_neg_cancel_right, abs_neg] at ht
  linarith

private lemma split_position (a : ℤ) (e q f g : ℕ) (hq : 0 < q) (hg : 0 < g)
    (hgap : e = f ∨ e + g ≤ f ∨ f + g ≤ e) :
    ((q : ℝ) * 10 ^ f) * ((a : ℝ) / (q * 10 ^ e)) =
      (↑(if e + g ≤ f then a * (10 : ℤ) ^ (f - (e + g)) else 0) : ℝ) * 10 ^ g +
      (if e = f then (a : ℝ) else 0) +
      (if f + g ≤ e then (a : ℝ) / 10 ^ (e - f) else 0) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  rcases hgap with he | he | he
  · rw [ite_eq_right (by omega : ¬ e + g ≤ f), ite_eq_left he, ite_eq_right (by omega : ¬ f + g ≤ e), he]
    simp only [Int.cast_zero, zero_mul, zero_add, add_zero]
    field_simp
  · rw [ite_eq_left he, ite_eq_right (by omega : e ≠ f), ite_eq_right (by omega : ¬ f + g ≤ e)]
    simp only [add_zero]
    push_cast
    rw [pow_sub₀ (10 : ℝ) (by norm_num) he, pow_add]
    field_simp
  · rw [ite_eq_right (by omega : ¬ e + g ≤ f), ite_eq_right (by omega : e ≠ f), ite_eq_left he]
    simp only [Int.cast_zero, zero_mul, add_zero, zero_add]
    rw [pow_sub₀ (10 : ℝ) (by norm_num) (by omega : f ≤ e)]
    field_simp

/-- A positive contribution at position f cannot be erased by earlier or
later contributions when the intervening empty bands cover the total cost. -/
theorem finite_gap {I : Type} [Fintype I] (a : I → ℤ) (e : I → ℕ) (q B f g : ℕ)
    (hq : 0 < q) (hg : 0 < g)
    (hb : ∀ i, (a i).natAbs ≤ B)
    (hgap : ∀ i, e i = f ∨ e i + g ≤ f ∨ f + g ≤ e i)
    (hsign : ∀ i, e i = f → 0 ≤ a i)
    (hw : ∃ i, e i = f ∧ 0 < a i)
    (hcost : 4 * Fintype.card I * B < 10^g) :
    1 / (2 * (q : ℝ) * 10^f) ≤ |∑ i, (a i : ℝ) / ((q : ℝ) * 10^e i)| := by
  let m (i : I) : ℤ := if e i + g ≤ f then a i * 10^(f - (e i + g)) else 0
  let u (i : I) : ℝ := if e i = f then (a i : ℝ) else 0
  let r (i : I) : ℝ := if f + g ≤ e i then (a i : ℝ) / 10^(e i - f) else 0
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hB (i : I) : |(a i : ℝ)| ≤ (B : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hb i
  have hc : 4 * (Fintype.card I : ℝ) * B < (10 : ℝ)^g := by exact_mod_cast hcost
  have hu : 1 ≤ ∑ i, u i := by
    obtain ⟨i, hi, ha⟩ := hw
    have hp (j : I) (_hj : j ∈ univ) : 0 ≤ u j := by
      unfold u
      split
      next h => exact Int.cast_nonneg (hsign j h)
      next => exact le_rfl
    have hi' : 1 ≤ u i := by
      simp only [u, hi, ite_true]
      exact_mod_cast (by omega : 1 ≤ a i)
    exact hi'.trans (single_le_sum hp (mem_univ i))
  have hstep : 2 * (∑ i, u i) ≤ 10^g := by
    have hp (j : I) (_hj : j ∈ univ) : u j ≤ (B : ℝ) := by
      unfold u
      split
      · exact (le_abs_self _).trans (hB j)
      · exact Nat.cast_nonneg B
    have ht := sum_le_card_nsmul univ u (B : ℝ) hp
    rw [card_univ, nsmul_eq_mul] at ht
    linarith
  have hr : |∑ i, r i| ≤ 1 / 2 := by
    have hp (i : I) (_hi : i ∈ univ) : |r i| ≤ (B : ℝ) / 10^g := by
      unfold r
      split
      next h =>
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10^(e i - f))]
        exact div_le_div₀ (by positivity) (hB i) (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      next => rw [abs_zero]; positivity
    have ht := sum_le_card_nsmul univ (fun i => |r i|) ((B : ℝ) / 10^g) hp
    rw [card_univ, nsmul_eq_mul, ← mul_div_assoc] at ht
    refine (abs_sum_le_sum_abs r univ).trans (ht.trans ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show (0 : ℝ) < 10^g by positivity]
  have hsplit : ((q : ℝ) * 10^f) * (∑ i, (a i : ℝ) / ((q : ℝ) * 10^(e i))) =
      ((↑(∑ i, m i) : ℝ) * 10^g + (∑ i, u i) + ∑ i, r i) := by
    rw [mul_sum, Int.cast_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => split_position (a i) (e i) q f g hq hg (hgap i))
  have hs := scaled_gap (∑ i, m i) g hu hstep hr
  rw [← hsplit, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < q * 10^f)] at hs
  rw [div_le_iff₀ (by positivity)]
  linarith

end Seam

#print axioms Seam.finite_gap
end
end SourceGap


section SourceDecimalIsolation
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
end SourceDecimalIsolation


section SourceDecimalPair
/-!
# Isolating the leading monomial of the decimal pair

The letters A, B, E denote exponent lists for the integer stream and
the odd- and even-width square streams. I and J count constant choices.
The weight equation is over the reals and the lexicographic order gives
priority to the degree in the square stream. L is a common shift.
-/

namespace DigitalSeam

theorem separate_axes {x y z w : ℕ}
    (he : (x : ℝ) + 2 * Real.sqrt 10 * y = (z : ℝ) + 2 * Real.sqrt 10 * w) :
    x = z ∧ y = w := by
  have hi : Irrational (Real.sqrt 10) := by norm_num
  have hy : y = w := by
    by_contra hne
    have hnt : (2 : ℤ) * ((y : ℤ) - w) ≠ 0 := by omega
    apply (hi.mul_intCast hnt).ne_int ((z : ℤ) - x)
    push_cast
    linarith
  subst w
  exact ⟨by exact_mod_cast (add_right_cancel he), rfl⟩

private lemma hit_row (L v : ℕ) (a : List ℕ) (hL : 0 < L)
    (hl : a.length ≤ v) (hw : weight a = row L v) :
    a.length = v ∧ a.Perm ((List.range v).map (fun j => L+j)) := by
  cases L with
  | zero => omega
  | succ p =>
    apply And.right (a := (0 : ℕ) = 0)
    apply decimal_isolation (D := 0) (m := 1) a (by positivity) (by decide)
      (by decide) (by decide) hl
    simpa only [zero_add, one_mul, row, weight] using hw.symm

/-- A contributor of no greater lexicographic degree which hits the
marked real weight uses all of both degrees and exactly the two marked
sets of exponents. No constant or even-width square is available. -/
theorem decimal_pair_isolation
    (A B E : List ℕ) (L c a I J : ℕ) (hL : 0 < L)
    (hlex : Prod.Lex (· < ·) (· ≤ ·)
      (B.length + E.length + J, A.length + I) (c, a))
    (he : (weight A : ℝ) + 2 * weight E + 2 * Real.sqrt 10 * weight B =
      (row L a : ℝ) + 2 * Real.sqrt 10 * row L c) :
    B.Perm ((List.range c).map (fun j => L+j)) ∧
    A.Perm ((List.range a).map (fun j => L+j)) ∧
    E = [] ∧ I = 0 ∧ J = 0 := by
  have eqs : weight A + 2 * weight E = row L a ∧ weight B = row L c := by
    apply separate_axes
    push_cast
    exact he
  rw [Prod.lex_def] at hlex
  dsimp only at hlex
  obtain ⟨hB, hpB⟩ := hit_row L c B hL (by omega) eqs.2
  have hempty : E = [] := List.length_eq_zero_iff.mp (by omega)
  have hw : weight A = row L a := by simpa [hempty, weight] using eqs.1
  obtain ⟨hA, hpA⟩ := hit_row L a A hL (by omega) hw
  exact ⟨hpB, hpA, hempty, by omega, by omega⟩

end DigitalSeam

#print axioms DigitalSeam.separate_axes
#print axioms DigitalSeam.decimal_pair_isolation
end SourceDecimalPair


section SourceSignedPair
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
end SourceSignedPair


section SourceWindowCore
/-!
# Relative positions in a moving decimal window

A free ultrafilter fixes a subsequence-independent choice of the finitely many
coordinates. A bounded normalized length either disappears or comes from
one fixed integer shift. The list construction keeps track of the missing
coordinates and the even-width square terms.
-/
open Filter Topology Finset DigitalSeam
noncomputable section
namespace Seam.Window

abbrev U := (hyperfilter ℕ).toFilter

def shift (n : ℕ) (j : ℤ) := ((n : ℤ) + j).toNat

theorem one_slot (N h f : ℕ → ℕ) (hN : Tendsto N U atTop) (hf : Monotone f)
    (c K : ℝ) (hc : 0 < c)
    (hlim : ∀ j : ℤ, Tendsto (fun n => (f (shift n j) : ℝ) / scale n)
      atTop (𝓝 (c * (10 : ℝ)^j)))
    (hbd : ∀ᶠ k in U, (f (h k) : ℝ) / scale (N k) ≤ K) :
    Tendsto (fun k => (f (h k) : ℝ) / scale (N k)) U (𝓝 0) ∨
      ∃ j : ℤ, Tendsto (fun k => (f (h k) : ℝ) / scale (N k)) U (𝓝 (c * (10 : ℝ)^j)) ∧
        ∀ᶠ k in U, h k = shift (N k) j := by
  by_cases lo : ∃ t : ℤ, ∀ᶠ k in U, t ≤ (h k : ℤ) - N k
  · right
    obtain ⟨t, ht⟩ := lo
    have hg : Tendsto (fun n : ℕ => c * (10 : ℝ)^n) atTop atTop :=
      Tendsto.const_mul_atTop hc (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    obtain ⟨z, hz⟩ := (hg.eventually (eventually_gt_atTop K)).exists
    have hz' : K < c * (10 : ℝ)^(z : ℤ) := by simpa using hz
    have hb := ((hlim z).comp hN).eventually_const_lt hz'
    have hI : ∀ᶠ k in U, ∃ i ∈ Set.Icc t (z : ℤ), (h k : ℤ) - N k = i := by
      filter_upwards [ht, hb, hbd] with k ht' hb' hk
      refine ⟨_, ⟨ht', ?_⟩, rfl⟩
      by_contra! hn
      have hh : shift (N k) z ≤ h k := by unfold shift; omega
      have hl : (f (shift (N k) z) : ℝ) / scale (N k) ≤ (f (h k) : ℝ) / scale (N k) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hf hh) (by positivity)
      exact (not_lt_of_ge (hl.trans hk)) hb'
    obtain ⟨j, _, hj⟩ := (Ultrafilter.eventually_exists_mem_iff
      (Set.finite_Icc t (z : ℤ))).mp hI
    have he : ∀ᶠ k in U, h k = shift (N k) j := by
      filter_upwards [hj] with k hk
      unfold shift
      omega
    refine ⟨j, ((hlim j).comp hN).congr' ?_, he⟩
    filter_upwards [he] with k hk
    simp only [Function.comp_apply, hk]
  · left
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      exact Eventually.of_forall fun _ => ha.trans_le (by positivity)
    intro b hb
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 10⁻¹) (by norm_num)).const_mul c
    rw [mul_zero] at hpow
    obtain ⟨z, hz⟩ := (hpow.eventually_lt_const hb).exists
    have hz' : c * (10 : ℝ)^(-(z:ℤ)) < b := by simpa [zpow_neg] using hz
    have hsmall := ((hlim (-(z:ℤ))).comp hN).eventually_lt_const hz'
    have hh : ∀ᶠ k in U, ¬ (-(z:ℤ) ≤ (h k : ℤ) - N k) :=
      Ultrafilter.eventually_not.mpr (fun hn => lo ⟨_, hn⟩)
    filter_upwards [hh, hsmall] with k hk hs
    have hle : h k ≤ shift (N k) (-(z:ℤ)) := by unfold shift; omega
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (by exact_mod_cast hf hle) (by positivity)) hs


def coeff (m : ℕ) : ℝ := if m = 0 then 1 else 2 * Real.sqrt 10

def idx (m n : ℕ) (j : ℤ) := (m+1) * shift n j + m

def slot (m : ℕ) (N h : ℕ → ℕ) : Prop :=
    Tendsto (fun k => (len m (h k) : ℝ) / scale (N k)) U (𝓝 0) ∨
    (m = 1 ∧ ∃ j : ℤ, Tendsto (fun k => (len m (h k) : ℝ) / scale (N k))
      U (𝓝 (2 * (10 : ℝ)^j))) ∨
    ∃ j : ℤ, Tendsto (fun k => (len m (h k) : ℝ) / scale (N k))
      U (𝓝 (coeff m * (10 : ℝ)^j)) ∧
      ∀ᶠ k in U, h k = idx m (N k) j

def total {d : ℕ} (m : ℕ) (h : Fin d → ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i, len m (h i k)

def readList (m n : ℕ) (A : List ℤ) : ℕ :=
  (A.map (fun j => len m (idx m n j))).sum

private theorem total_cons {d : ℕ} (m : ℕ) (h : Fin (d+1) → ℕ → ℕ) (k : ℕ) :
    total m h k = len m (h 0 k) + total m (fun i : Fin d => h i.succ) k := by
  unfold total
  rw [Fin.sum_univ_succ]

private theorem total_limit {d : ℕ} (m : ℕ) (h : Fin (d+1) → ℕ → ℕ)
    (N : ℕ → ℕ) {x y : ℝ}
    (h0 : Tendsto (fun k => (len m (h 0 k) : ℝ) / scale (N k)) U (𝓝 x))
    (h1 : Tendsto (fun k => (total m (fun i : Fin d => h i.succ) k : ℝ) /
      scale (N k)) U (𝓝 y)) :
    Tendsto (fun k => (total m h k : ℝ) / scale (N k)) U (𝓝 (x+y)) := by
  apply (h0.add h1).congr'
  exact Eventually.of_forall fun k => by simp only [total_cons, Nat.cast_add, add_div]

theorem collect (N : ℕ → ℕ) (hN : Tendsto N U atTop) (m d : ℕ)
    (h : Fin d → ℕ → ℕ) (hs : ∀ i, slot m N (h i)) :
    ∃ (A E : List ℤ) (I : ℕ),
    A.length + E.length + I = d ∧ (m = 0 → E = []) ∧
    Tendsto (fun k => (total m h k : ℝ) / scale (N k))
      U (𝓝 (coeff m * zweight A + 2 * zweight E)) ∧
    (E = [] → I = 0 → ∀ᶠ k in U,
      total m h k = readList m (N k) A ∧ ∀ i, 0 < h i k) := by
  induction d with
  | zero =>
    refine ⟨[], [], 0, rfl, fun _ => rfl, ?_, ?_⟩
    · simp [total, zweight]
    · simp [total, readList]
  | succ d ih =>
    obtain ⟨A, E, I, hl, hm, ht, he⟩ :=
      ih (fun i => h i.succ) (fun i => hs i.succ)
    rcases hs 0 with hz | ⟨hm', j, hj⟩ | ⟨j, hj, hj'⟩
    · refine ⟨A, E, I+1, by omega, hm, ?_, by simp⟩
      simpa only [zero_add] using total_limit m h N hz ht
    · refine ⟨A, j :: E, I, ?_, by omega, ?_, by simp⟩
      · simp only [List.length_cons]
        omega
      have hx := total_limit m h N hj ht
      rw [show coeff m * zweight A + 2 * zweight (j :: E) =
          2 * (10:ℝ)^j + (coeff m * zweight A + 2 * zweight E) by
        simp only [zweight, List.map_cons, List.sum_cons]
        ring]
      exact hx
    · refine ⟨j :: A, E, I, ?_, hm, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · have hx := total_limit m h N hj ht
        rw [show coeff m * zweight (j :: A) + 2 * zweight E =
            coeff m * (10:ℝ)^j + (coeff m * zweight A + 2 * zweight E) by
          simp only [zweight, List.map_cons, List.sum_cons]
          ring]
        exact hx
      · intro hE hI
        filter_upwards [he hE hI, hj', hN.eventually (eventually_gt_atTop (-j).toNat)]
          with k hk hk' hk''
        constructor
        · rw [total_cons, hk', hk.1]
          simp only [readList, List.map_cons, List.sum_cons]
        · intro i
          refine Fin.cases ?_ (fun i => hk.2 i) i
          rw [hk']
          have hpos : 0 < shift (N k) j := by unfold shift; omega
          unfold idx
          positivity

private lemma range_ofFn (v : ℕ) :
    List.range v = List.ofFn (fun i : Fin v => i.val) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [List.range_succ_eq_map, List.ofFn_succ, ih, List.map_ofFn]
    rfl

theorem read_marks (n m v : ℕ) :
    readList m n (marks 0 v) = ∑ i : Fin v, len m ((m+1)*(n+i.val) + m) := by
  simp only [readList, marks, range_ofFn, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, idx, shift, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [show ((n : ℤ) + (i.val : ℤ)).toNat = n + i.val by omega]

theorem marks_sum (v : ℕ) :
    zweight (marks 0 v) = ∑ i : Fin v, (10 : ℝ)^i.val := by
  simp [zweight, marks, range_ofFn, List.map_ofFn, List.sum_ofFn]

theorem read_perm {A B : List ℤ} (n m : ℕ) (hp : A.Perm B) :
    readList m n A = readList m n B :=
  (hp.map (fun j => len m (idx m n j))).sum_eq

theorem scale_pos : ∀ᶠ n in atTop, 0 < (scale n : ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold scale
  positivity

end Seam.Window
end
end SourceWindowCore


section SourceLimits
/-!
# Moving decimal boundaries

The exact digit count differs from width times the real threshold by a
controlled endpoint correction.  We use the same estimate for both streams.
-/
open Filter Topology Finset
noncomputable section
namespace Seam
open Digital.Blocks

private def a (m h : ℕ) : ℕ := threshold 10 (m+1) (by omega) h

private lemma a_upper (m h : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (he : x^(m+1) = (10:ℝ)^h) :
    x ≤ (a m h : ℝ) ∧ (a m h : ℝ) ≤ x + 1 := by
  constructor
  · apply (pow_le_pow_iff_left₀ hx (by positivity) (Nat.succ_ne_zero m)).mp
    rw [he]
    have hz : (10:ℕ)^h ≤ (a m h)^(m+1) :=
      (threshold_le_iff 10 (m+1) (by omega) h _).mp le_rfl
    exact_mod_cast hz
  · have h1 : (10:ℝ)^h ≤ (⌈x⌉₊:ℝ)^(m+1) := by
      rw [← he]
      exact pow_le_pow_left₀ hx (Nat.le_ceil x) _
    have h2 : a m h ≤ ⌈x⌉₊ :=
      (threshold_le_iff 10 (m+1) (by omega) h _).mpr (by exact_mod_cast h1)
    exact (Nat.cast_le.mpr h2).trans (Nat.ceil_lt_add_one hx).le

private lemma a_step (m : ℕ) (hm : m ≤ 1) (h : ℕ) :
    3 * a m h ≤ 2 * a m (h+1) := by
  obtain ⟨x,hx,he⟩ : ∃ x : ℝ, 0 ≤ x ∧ x^(m+1) = (10:ℝ)^h := by
    rcases Nat.eq_zero_or_pos m with h0|h1
    · subst m
      exact ⟨10^h, by positivity, pow_one _⟩
    · have : m = 1 := by omega
      subst m
      exact ⟨Real.sqrt (10^h), by positivity, Real.sq_sqrt (by positivity)⟩
  have ho : 1 ≤ x := by
    apply (pow_le_pow_iff_left₀ zero_le_one hx (Nat.succ_ne_zero m)).mp
    rw [he, one_pow]
    exact one_le_pow₀ (by norm_num)
  have hu := (a_upper m h x hx he).2
  have he' : (10:ℝ)^(h+1) ≤ (a m (h+1):ℝ)^(m+1) := by
    have hz : (10:ℕ)^(h+1) ≤ (a m (h+1))^(m+1) :=
      (threshold_le_iff 10 (m+1) (by omega) (h+1) _).mp le_rfl
    exact_mod_cast hz
  have hl : 3*x ≤ (a m (h+1):ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (Nat.succ_ne_zero m)).mp
    apply le_trans _ he'
    rw [mul_pow, he, pow_succ (10:ℝ) h, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    interval_cases m <;> norm_num
  have hh : 3 * (a m h : ℝ) ≤ 2 * (a m (h+1) : ℝ) := by linarith
  exact_mod_cast hh

theorem len_strict (m : ℕ) (hm : m ≤ 1) : StrictMono (len m) := by
  apply strictMono_nat_of_lt_succ
  intro h
  have h1 := a_step m hm h
  have h2 : 0 < a m h := threshold_pos 10 (m+1) (by norm_num) (by omega) h
  change width (a m) h < width (a m) (h+1)
  rw [width_succ]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) (by omega))

private lemma len_bounds (m : ℕ) (hm : m ≤ 1) (h : ℕ) (x : ℝ)
    (hx : 0 ≤ x) (he : x^(m+1) = (10:ℝ)^h) :
    ((h:ℝ)-2)*x ≤ (len m h : ℝ) ∧ (len m h : ℝ) ≤ h*(x+1) := by
  have ha : Monotone (a m) := threshold_mono 10 (m+1) (by norm_num) (by omega)
  have hs : ∑ j ∈ range h, a m j ≤ 2 * a m h := by
    clear he
    induction h with
    | zero => simp
    | succ h ih =>
      rw [sum_range_succ]
      have ht := a_step m hm h
      omega
  have hh : len m h + ∑ j ∈ range h, a m j = h * a m h := width_add_sum (a m) ha h
  have hu : (len m h : ℝ) ≤ (h:ℝ) * a m h := by
    exact_mod_cast (show len m h ≤ h * a m h by omega)
  have hl : (h:ℝ) * (a m h:ℝ) ≤ (len m h:ℝ) + 2 * a m h := by
    exact_mod_cast (show h * a m h ≤ len m h + 2 * a m h by omega)
  obtain ⟨hlo,hhi⟩ := a_upper m h x hx he
  constructor
  · by_cases hz : (h:ℝ) < 2
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx) (by positivity)
    · exact (mul_le_mul_of_nonneg_left hlo (by linarith : 0 ≤ (h:ℝ)-2)).trans (by linarith)
  · exact hu.trans (mul_le_mul_of_nonneg_left hhi (by positivity))

private lemma len_limit (m : ℕ) (hm : m ≤ 1) (h : ℕ → ℕ) (d b x : ℝ) (hx : 0 ≤ x)
    (hw : ∀ᶠ N : ℕ in atTop, (h N:ℝ) = d * N + b ∧
      ((10:ℝ)^N*x)^(m+1) = (10:ℝ)^h N) :
    Tendsto (fun N : ℕ => (len m (h N) : ℝ) / scale N) atTop (𝓝 (d*x)) := by
  have hl : Tendsto (fun N : ℕ => (d+(b-2)/N)*x) atTop (𝓝 (d*x)) := by
    simpa using ((tendsto_natCast_atTop_atTop.const_div_atTop (b-2)).const_add d).mul_const x
  have hu : Tendsto (fun N : ℕ => (d+b/N)*(x+1/(10:ℝ)^N)) atTop (𝓝 (d*x)) := by
    have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 10 by norm_num)
    simpa using ((tendsto_natCast_atTop_atTop.const_div_atTop b).const_add d).mul
      ((hp.const_div_atTop 1).const_add x)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hw, eventually_gt_atTop 0] with N hN hp
    have hb := (len_bounds m hm (h N) (10^N*x) (by positivity) hN.2).1
    rw [hN.1] at hb
    apply (le_div_iff₀ (by unfold scale; positivity : 0 < (scale N:ℝ))).mpr
    simp only [scale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    convert hb using 1
    field_simp
    ring
  · filter_upwards [hw, eventually_gt_atTop 0] with N hN hp
    have hb := (len_bounds m hm (h N) (10^N*x) (by positivity) hN.2).2
    rw [hN.1] at hb
    apply (div_le_iff₀ (by unfold scale; positivity : 0 < (scale N:ℝ))).mpr
    simp only [scale, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    convert hb using 1
    field_simp

private lemma shift_z (j : ℤ) :
    ∀ᶠ N : ℕ in atTop, (((N:ℤ)+j).toNat : ℝ) = (N:ℝ)+j ∧
      (10:ℝ)^N * 10^j = 10^((N:ℤ)+j).toNat := by
  filter_upwards [eventually_ge_atTop (-j).toNat] with N hN
  have ht : (((N:ℤ)+j).toNat : ℤ) = (N:ℤ)+j := Int.toNat_of_nonneg (by omega)
  constructor
  · exact_mod_cast ht
  · rw [← zpow_natCast (10:ℝ) N, ← zpow_add₀ (by norm_num), ← ht, zpow_natCast, Int.toNat_natCast]

theorem len0_lim_z (j : ℤ) :
    Tendsto (fun N : ℕ => (len 0 ((N:ℤ)+j).toNat : ℝ) / scale N) atTop
      (𝓝 ((10:ℝ)^j)) := by
  rw [← one_mul ((10:ℝ)^j)]
  apply len_limit 0 (by decide) (fun N => ((N:ℤ)+j).toNat) 1 (j:ℝ) _ (by positivity)
  filter_upwards [shift_z j] with N hN
  simpa using hN

theorem len1even_lim_z (j : ℤ) :
    Tendsto (fun N : ℕ => (len 1 (2*((N:ℤ)+j).toNat) : ℝ) / scale N) atTop
      (𝓝 (2*(10:ℝ)^j)) := by
  apply len_limit 1 (by decide) (fun N => 2*((N:ℤ)+j).toNat) 2 (2*j) _ (by positivity)
  filter_upwards [shift_z j] with N hN
  constructor
  · push_cast
    rw [hN.1]; ring
  · rw [hN.2, ← pow_mul, mul_comm]

theorem len1odd_lim_z (j : ℤ) :
    Tendsto (fun N : ℕ => (len 1 (2*((N:ℤ)+j).toNat+1) : ℝ) / scale N) atTop
      (𝓝 (2*Real.sqrt 10*(10:ℝ)^j)) := by
  rw [mul_assoc]
  apply len_limit 1 (by decide) (fun N => 2*((N:ℤ)+j).toNat+1) 2 (2*j+1) _ (by positivity)
  filter_upwards [shift_z j] with N hN
  constructor
  · push_cast
    rw [hN.1]; ring
  · rw [mul_left_comm, hN.2, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul,
      pow_succ, mul_comm, mul_comm _ 2]

theorem len0_lim (j : ℕ) :
    Tendsto (fun N : ℕ => (len 0 (N+j) : ℝ) / scale N) atTop (𝓝 ((10:ℝ)^j)) := by
  simpa only [← Int.natCast_add, Int.toNat_natCast, zpow_natCast] using len0_lim_z (j:ℤ)

theorem len1even_lim (j : ℕ) :
    Tendsto (fun N : ℕ => (len 1 (2*(N+j)) : ℝ) / scale N) atTop (𝓝 (2*(10:ℝ)^j)) := by
  simpa only [← Int.natCast_add, Int.toNat_natCast, zpow_natCast] using len1even_lim_z (j:ℤ)

theorem len1odd_lim (j : ℕ) :
    Tendsto (fun N : ℕ => (len 1 (2*(N+j)+1) : ℝ) / scale N) atTop
      (𝓝 (2*Real.sqrt 10*(10:ℝ)^j)) := by
  simpa only [← Int.natCast_add, Int.toNat_natCast, zpow_natCast] using len1odd_lim_z (j:ℤ)

theorem target_lim (t : ℕ × ℕ) :
    Tendsto (fun N : ℕ => (target N t : ℝ) / scale N) atTop
      (𝓝 ((∑ i : Fin t.1, (10:ℝ)^i.val) +
        (∑ i : Fin t.2, 2*Real.sqrt 10*(10:ℝ)^i.val))) := by
  simp only [target, Nat.cast_add, Nat.cast_sum, add_div, Finset.sum_div]
  exact (tendsto_finsetSum _ (fun i _ => len0_lim i.val)).add
    (tendsto_finsetSum _ (fun i _ => len1odd_lim i.val))

theorem target_bound (t : ℕ × ℕ) :
    ∃ M : ℕ, ∀ᶠ N : ℕ in atTop, target N t ≤ M * scale N := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((∑ i : Fin t.1, (10:ℝ)^i.val) +
        (∑ i : Fin t.2, 2*Real.sqrt 10*(10:ℝ)^i.val))
  refine ⟨M, ?_⟩
  filter_upwards [(target_lim t).eventually_lt_const hM, eventually_gt_atTop 0] with N hN hp
  have hh := (div_lt_iff₀ (by unfold scale; positivity : 0 < (scale N:ℝ))).mp hN
  exact_mod_cast hh.le

theorem width_huge (m : ℕ) (hm : m ≤ 1) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, M * scale N ≤ len m (4*N) := by
  obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < 10 by norm_num)).eventually (eventually_gt_atTop (M:ℝ))).exists
  rcases Nat.eq_zero_or_pos m with h0|h1
  · subst m
    filter_upwards [(len0_lim j).eventually_const_lt hj, eventually_ge_atTop j,
      eventually_gt_atTop 0] with N hN hjN hp
    have hh := (lt_div_iff₀ (by unfold scale; positivity : 0 < (scale N:ℝ))).mp hN
    exact le_trans (by exact_mod_cast hh.le : M * scale N ≤ len 0 (N+j))
      ((len_strict 0 (by decide)).monotone (by omega))
  · have he : m = 1 := by omega
    subst m
    have hj' : (M:ℝ) < 2*10^j := by linarith [show (0:ℝ) ≤ M by positivity]
    filter_upwards [(len1even_lim j).eventually_const_lt hj', eventually_ge_atTop j,
      eventually_gt_atTop 0] with N hN hjN hp
    have hh := (lt_div_iff₀ (by unfold scale; positivity : 0 < (scale N:ℝ))).mp hN
    exact le_trans (by exact_mod_cast hh.le : M * scale N ≤ len 1 (2*(N+j)))
      ((len_strict 1 (by decide)).monotone (by omega))

end Seam
#print axioms Seam.len0_lim_z
#print axioms Seam.len1even_lim_z
#print axioms Seam.len1odd_lim_z
#print axioms Seam.len_strict
#print axioms Seam.target_bound
#print axioms Seam.width_huge
end
end SourceLimits


section SourceWindow
/-!
# Uniform separation from the marked exponent

Any counterexample sequence forces a matching limit of normalized
lengths. Exact separation of the two real axes and of the signed exponent
lists then shows that the match is an actual permutation for all indices
in a set belonging to the free ultrafilter. That contradicts the choice
of the sequence.
-/
open Filter Topology Finset DigitalSeam
noncomputable section
namespace Seam
namespace Window

private lemma slot_zero (N h : ℕ → ℕ) (hN : Tendsto N U atTop) (K : ℝ)
    (hbd : ∀ᶠ k in U, (len 0 (h k) : ℝ) / scale (N k) ≤ K) : slot 0 N h := by
  rcases one_slot N h (len 0) hN (len_strict 0 (by decide)).monotone 1 K
    (by norm_num) (fun j => by rw [one_mul]; exact len0_lim_z j) hbd with
    hz | ⟨j, hj, he⟩
  · exact .inl hz
  · exact .inr (.inr ⟨j, hj, by simpa [idx] using he⟩)

private lemma slot_one (N h : ℕ → ℕ) (hN : Tendsto N U atTop) (K : ℝ)
    (hbd : ∀ᶠ k in U, (len 1 (h k) : ℝ) / scale (N k) ≤ K) : slot 1 N h := by
  let d := fun k => h k / 2
  have hpar : (∀ᶠ k in U, h k = 2 * d k) ∨ (∀ᶠ k in U, h k = 2 * d k + 1) := by
    apply Ultrafilter.eventually_or.mp
    exact Eventually.of_forall fun k => by dsimp [d]; omega
  rcases hpar with he | ho
  · have hb : ∀ᶠ k in U, (len 1 (2*d k) : ℝ) / scale (N k) ≤ K := by
      filter_upwards [he, hbd] with k hk hb
      rwa [← hk]
    have hc : (fun k => (len 1 (2*d k) : ℝ) / scale (N k)) =ᶠ[U]
        (fun k => (len 1 (h k) : ℝ) / scale (N k)) := by
      filter_upwards [he] with k hk
      simp only [hk]
    rcases one_slot N d (fun n => len 1 (2*n)) hN
      (fun i j hij => (len_strict 1 (by decide)).monotone (by omega))
      2 K (by norm_num) len1even_lim_z hb with hz | ⟨j,hj,_⟩
    · exact .inl (hz.congr' hc)
    · exact .inr (.inl ⟨rfl, j, hj.congr' hc⟩)
  · have hb : ∀ᶠ k in U, (len 1 (2*d k+1) : ℝ) / scale (N k) ≤ K := by
      filter_upwards [ho, hbd] with k hk hb
      rwa [← hk]
    have hc : (fun k => (len 1 (2*d k+1) : ℝ) / scale (N k)) =ᶠ[U]
        (fun k => (len 1 (h k) : ℝ) / scale (N k)) := by
      filter_upwards [ho] with k hk
      simp only [hk]
    rcases one_slot N d (fun n => len 1 (2*n+1)) hN
      (fun i j hij => (len_strict 1 (by decide)).monotone (by omega))
      (2 * Real.sqrt 10) K (by positivity) len1odd_lim_z hb with hz | ⟨j,hj,hj'⟩
    · exact .inl (hz.congr' hc)
    · refine .inr (.inr ⟨j, hj.congr' hc, ?_⟩)
      filter_upwards [ho, hj'] with k hk hkj
      rw [hk, hkj]
      rfl

private def value (t : ℕ × ℕ) : ℝ :=
  zweight (marks 0 t.1) + 2 * Real.sqrt 10 * zweight (marks 0 t.2)

private theorem target_value (t : ℕ × ℕ) :
    Tendsto (fun n => (target n t : ℝ) / scale n) atTop (𝓝 (value t)) := by
  simp only [value, marks_sum, Finset.mul_sum]
  exact target_lim t

private theorem uniform_match (p t : ℕ × ℕ) (hp : Before p t)
    (N : ℕ → ℕ) (hN : Tendsto N U atTop) (w : ∀ k, Word (N k) p)
    (hw : Tendsto (fun k => (expo (w k) : ℝ) / scale (N k)) U (𝓝 (value t))) :
    ∀ᶠ k in U, expo (w k) = target (N k) t ∧ p = t ∧
        (∀ i, 0 < ((w k).1 i).val) ∧ (∀ i, 0 < ((w k).2 i).val) := by
  let f := fun i k => ((w k).1 i).val
  let g := fun i k => ((w k).2 i).val
  have hbd := hw.eventually_lt_const (lt_add_one (value t))
  have hf : ∀ i, slot 0 N (f i) := by
    intro i
    apply slot_zero N (f i) hN (value t + 1)
    filter_upwards [hbd] with k hk
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hk.le
    have hh : len 0 (f i k) ≤ expo (w k) := by
      unfold expo
      exact le_trans (Finset.single_le_sum (f := fun i => len 0 (f i k))
        (fun _ _ => Nat.zero_le _) (mem_univ i)) (Nat.le_add_right _ _)
    exact_mod_cast hh
  have hg : ∀ i, slot 1 N (g i) := by
    intro i
    apply slot_one N (g i) hN (value t + 1)
    filter_upwards [hbd] with k hk
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hk.le
    have hh : len 1 (g i k) ≤ expo (w k) := by
      unfold expo
      exact le_trans (Finset.single_le_sum (f := fun i => len 1 (g i k))
        (fun _ _ => Nat.zero_le _) (mem_univ i)) (Nat.le_add_left _ _)
    exact_mod_cast hh
  obtain ⟨A, E', I, ha, he', hA, h0⟩ := collect N hN 0 p.1 f hf
  obtain ⟨B, E, J, hb, _, hB, h1⟩ := collect N hN 1 p.2 g hg
  specialize he' rfl
  subst E'
  simp only [List.length_nil, add_zero] at ha
  have hlex : Prod.Lex (· < ·) (· ≤ ·)
      (B.length + E.length + J, A.length + I) (t.2, t.1) := by
    rw [hb, ha]
    exact hp
  have hlim : Tendsto (fun k => (expo (w k) : ℝ) / scale (N k))
      U (𝓝 (coeff 0 * zweight A + 2 * zweight [] +
        (coeff 1 * zweight B + 2 * zweight E))) := by
    apply (hA.add hB).congr'
    exact Eventually.of_forall fun k => by simp only [expo, total, Nat.cast_add, add_div, f, g]
  have heq : zweight A + 2 * zweight E + 2 * Real.sqrt 10 * zweight B = value t := by
    rw [← tendsto_nhds_unique hlim hw]
    simp [coeff, zweight]
    ring
  obtain ⟨hpB, hpA, hE, hI, hJ⟩ :=
    signed_pair_isolation A B E 0 t.2 t.1 I J hlex heq
  have peq : p = t := by
    have ha' := hpA.length_eq
    have hb' := hpB.length_eq
    simp only [marks, List.length_map, List.length_range] at ha' hb'
    rw [hE, List.length_nil] at hb
    exact Prod.ext (by omega) (by omega)
  filter_upwards [h0 rfl hI, h1 hE hJ] with k hk hl
  refine ⟨?_, peq, hk.2, hl.2⟩
  change total 0 f k + total 1 g k = _
  rw [hk.1, hl.1, read_perm _ _ hpA, read_perm _ _ hpB, read_marks, read_marks]
  simp [target]

end Window

open Window

/-- A uniform gap outside the exact marked words. -/
theorem window (p t : ℕ × ℕ) (hp : Before p t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop, ∀ w : Word N p,
      (expo w = target N t ∧ p = t ∧ (∀ i, 0 < (w.1 i).val) ∧ (∀ i, 0 < (w.2 i).val)) ∨
      ε * (scale N : ℝ) ≤ |(expo w : ℝ) - (target N t : ℝ)| := by
  by_contra h
  have bad : ∀ k : ℕ, ∃ N : ℕ, k ≤ N ∧ ∃ w : Word N p,
      ¬ (expo w = target N t ∧ p = t ∧ (∀ i, 0 < (w.1 i).val) ∧ (∀ i, 0 < (w.2 i).val)) ∧
      |(expo w : ℝ) - (target N t : ℝ)| < (1 / ((k:ℝ) + 1)) * scale N := by
    intro k
    by_contra he
    refine h ⟨1 / ((k:ℝ) + 1), by positivity, eventually_atTop.mpr ⟨k, ?_⟩⟩
    intro N hn w
    by_contra hnw
    exact he ⟨N, hn, w, fun h' => hnw (.inl h'), lt_of_not_ge fun h' => hnw (.inr h')⟩
  choose N hn w hbad hsmall using bad
  have hN : Tendsto N U atTop :=
    (tendsto_atTop_mono hn tendsto_id).mono_left Nat.hyperfilter_le_atTop
  have hzero : Tendsto (fun k => (expo (w k) : ℝ) / scale (N k) -
      (target (N k) t : ℝ) / scale (N k)) U (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr ?_
    have hlim : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 1)) U (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [hN.eventually Window.scale_pos] with k hpos
    simp only [Function.comp_apply, ← sub_div, abs_div, abs_of_pos hpos]
    exact (div_le_iff₀ hpos).mpr (hsmall k).le
  have he : Tendsto (fun k => (expo (w k) : ℝ) / scale (N k)) U (𝓝 (value t)) := by
    simpa only [Function.comp_def, zero_add, sub_add_cancel]
      using hzero.add ((target_value t).comp hN)
  obtain ⟨k, hk⟩ := (uniform_match p t hp N hN w he).exists
  exact hbad k hk

end Seam

#print axioms Seam.window
end
end SourceWindow


section SourceIsolate
/-!
# A finite lower bound at the marked exponent
The finite polynomial is expanded into words. All words landing at
the target have the same sign, and the explicit marked word occurs.
-/
open Filter Topology Finset
noncomputable section
namespace Seam
def Clear (s : Finset (ℕ × ℕ)) (t : ℕ × ℕ) (N g : ℕ) : Prop :=
  ∀ r ∈ s, ∀ w : Word N r,
    (expo w = target N t ∧ r = t ∧ (∀ i, 0 < (w.1 i).val) ∧ (∀ i, 0 < (w.2 i).val)) ∨
    expo w + g ≤ target N t ∨ target N t + g ≤ expo w

theorem clearance (s : Finset (ℕ × ℕ)) (t : ℕ × ℕ) (ht : ∀ r ∈ s, Before r t)
    (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ N : ℕ in atTop, ∀ H : ℕ,
      (H:ℝ) ≤ δ * (scale N:ℝ) → Clear s t N (cost s.card d 1 N + H) := by
  classical
  have hw (r : ↥s) := window r.val t (ht _ r.property)
  choose ε hε hwin using hw
  let T : Finset ℝ := insert 1 (univ.image (fun i => ε i / 2))
  let δ := T.min' ⟨1, mem_insert_self ..⟩
  have hδ : 0 < δ := by
    have hh : δ ∈ T := min'_mem T _
    rcases mem_insert.mp hh with he | hi
    · exact he.symm ▸ (by norm_num : (0:ℝ)<1)
    obtain ⟨i,_,e⟩ := mem_image.mp hi
    rw [← e]
    exact half_pos (hε i)
  refine ⟨δ, hδ, min'_le _ _ (mem_insert_self ..), ?_⟩
  filter_upwards [cost_small s.card d 1 δ hδ, Filter.eventually_all.mpr hwin] with N hc hwN
  intro H hH r hr w
  let i : ↥s := ⟨r,hr⟩
  rcases hwN i w with h | h
  · exact Or.inl h
  right
  have hb : δ ≤ ε i / 2 := min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
  have hgap : ((cost s.card d 1 N + H:ℕ):ℝ) ≤ |(expo w : ℝ) - (target N t : ℝ)| := by
    apply le_trans _ h
    push_cast
    linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (scale N))]
  rcases le_total (expo w) (target N t) with hu | hu
  · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hu))] at hgap
    left
    exact_mod_cast (show (expo w : ℝ) + ↑(cost s.card d 1 N + H : ℕ) ≤ ↑(target N t) by linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hu))] at hgap
    right
    exact_mod_cast (show (target N t : ℝ) + ↑(cost s.card d 1 N + H : ℕ) ≤ ↑(expo w) by linarith)

theorem witness_word (t : ℕ × ℕ) (N : ℕ) (hN : degree t + 1 ≤ N) :
    ∃ w : Word N t, expo w = target N t ∧
      (∀ i, 0 < (w.1 i).val) ∧ (∀ i, 0 < (w.2 i).val) := by
  unfold degree at hN
  refine ⟨(fun i => ⟨N+i.val, by omega⟩, fun i => ⟨2*(N+i.val)+1, by omega⟩),
    rfl, fun i => ?_, fun i => ?_⟩ <;> dsimp <;> omega

theorem partial_lower (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℤ) (t : ℕ × ℕ)
    (ht : t ∈ s) (hp : 0 < p t * (-1 : ℤ)^degree t) (N d H : ℕ)
    (hN : degree t + 1 ≤ N) (hd : ∀ r ∈ s, degree r ≤ d)
    (hH : ∀ r ∈ s, (p r).natAbs ≤ 10^H)
    (sep : Clear s t N (cost s.card d 1 N + H)) :
    1 / (2 * ((rowDen N ^ d : ℕ):ℝ) * 10^(target N t)) ≤ |partialValue s p N| := by
  classical
  let g := cost s.card d 1 N + H
  have hg : 0 < g := by unfold g cost; omega
  let q := rowDen N ^ d
  have hq : 0 < q := pow_pos (common_pos _) _
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let B := 10^H * 100^d * q
  let e (i : Words s N) := expo i.2
  have cert (i : Words s N) : ∃ z : ℤ, (z:ℝ) = factor p i.2 * (q:ℝ) := by
    simpa only [q, Nat.cast_pow] using factor_den p i.2 (hd _ i.1.property)
  choose a ha using cert
  have hb (i : Words s N) : (a i).natAbs ≤ B := by
    have h : |(a i : ℝ)| ≤ (B:ℝ) := by
      rw [ha, abs_mul, abs_of_pos hq']
      unfold B
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow 100, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right
        (factor_bound p i.2 (hH _ i.1.property) (hd _ i.1.property)) hq'.le
    apply Nat.cast_le (α := ℝ) |>.mp
    simpa using h
  have hgap (i : Words s N) :
      e i = target N t ∨ e i + g ≤ target N t ∨ target N t + g ≤ e i := by
    rcases sep _ i.1.property i.2 with h | h
    · exact .inl h.1
    · exact .inr h
  have hpos (i : Words s N) (hi : e i = target N t) : 0 < a i := by
    rcases sep _ i.1.property i.2 with ⟨_,h,hu,hv⟩ | h
    · have ht' : 0 < p i.1.val * (-1:ℤ)^degree i.1.val := by rw [h]; exact hp
      have : (0:ℝ) < a i := by
        rw [ha]
        exact mul_pos (factor_pos p i.2 ht' hu hv) hq'
      exact_mod_cast this
    · change expo i.2 = target N t at hi
      unfold g at hg
      omega
  obtain ⟨w, hw, _, _⟩ := witness_word t N hN
  let i : Words s N := ⟨⟨t,ht⟩,w⟩
  have hc : 4 * Fintype.card (Words s N) * B < 10^g := by
    unfold g
    rw [pow_add]
    convert Nat.mul_lt_mul_of_pos_right (cost_ok s N d 1 hd) (by positivity : 0 < (10:ℕ)^H) using 1
    unfold B q
    ring
  have hh := finite_gap a e q B (target N t) g hq hg hb hgap (fun j hj => (hpos j hj).le)
    ⟨i,hw,hpos i hw⟩ hc
  rw [expansion]
  convert hh using 2
  congr 1
  funext j
  rw [ha]
  dsimp only [e]
  field_simp
end Seam
end
end SourceIsolate


section SourceFast
/-!
# Substitution in a fixed polynomial

At every prescribed scale a single extra power of 10^(scale N)
absorbs any fixed multiplier. This gives stability under finite
addition and under multiplication by an eventually bounded sequence.
-/

open Filter Finset
noncomputable section
namespace Seam

private lemma absorb_factor {u : ℕ → ℝ} (h : Small u)
    (C : ℝ) (M : ℕ) :
    ∀ᶠ N in atTop, C * |u N| ≤ 1 / (10 : ℝ)^(M * scale N) := by
  obtain ⟨K, hK⟩ := exists_nat_ge C
  filter_upwards [h (M + 1), eventually_ge_atTop K] with N hN hNK
  have hk : K ≤ 10 ^ (scale N) :=
    (hNK.trans (Nat.le_mul_of_pos_right N (by positivity : 0 < (10 : ℕ)^N))).trans
      (Nat.lt_pow_self (a := 10) (by decide)).le
  have hc : C ≤ (10 : ℝ)^scale N := hK.trans (by exact_mod_cast hk)
  calc
    _ ≤ (10 : ℝ)^scale N * |u N| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    _ ≤ (10 : ℝ)^scale N * (1 / 10^((M+1) * scale N)) :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    _ = _ := by
      rw [add_mul, one_mul, pow_add]
      field_simp

private lemma add_small {u v : ℕ → ℝ} (hu : Small u) (hv : Small v) :
    Small (fun N => u N + v N) := by
  intro M
  filter_upwards [absorb_factor hu 2 M, absorb_factor hv 2 M] with N hN hN'
  exact (abs_add_le _ _).trans (by linarith)

private lemma mul_small {u v : ℕ → ℝ} {C : ℝ} (hu : Small u)
    (hv : ∀ᶠ N in atTop, |v N| ≤ C) : Small (fun N => u N * v N) := by
  intro M
  filter_upwards [absorb_factor hu C M, hv] with N hN hN'
  rw [abs_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_right hN' (abs_nonneg _)).trans hN

private lemma mul_diff_small {x y : ℝ} {X Y : ℕ → ℝ}
    (hx : Small (fun N => x - X N)) (hy : Small (fun N => y - Y N)) :
    Small (fun N => x*y - X N * Y N) := by
  have hX : ∀ᶠ N in atTop, |X N| ≤ |x| + 1 := by
    filter_upwards [hx 0] with N hn
    simp only [zero_mul, pow_zero, div_one] at hn
    have ht := abs_add_le (X N - x) x
    rw [sub_add_cancel, abs_sub_comm] at ht
    linarith
  have hy' : ∀ᶠ _N : ℕ in atTop, |y| ≤ |y| := Eventually.of_forall fun _ => le_rfl
  have hs := add_small (mul_small hx (v := fun _ => y) hy') (mul_small hy hX)
  convert hs using 1
  funext N
  ring

private lemma const_diff_small (x : ℝ) : Small (fun _ => x - x) := by
  intro M
  exact Eventually.of_forall fun N => by rw [sub_self, abs_zero]; positivity

private lemma pow_diff_small {x : ℝ} {X : ℕ → ℝ}
    (hx : Small (fun N => x - X N)) (k : ℕ) :
    Small (fun N => x^k - (X N)^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const_diff_small 1
  | succ k ih =>
    simp only [pow_succ]
    exact mul_diff_small (X := fun N => X N ^ k) ih hx

private lemma sum_small {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ)
    (h : ∀ i, Small (u i)) : Small (fun N => ∑ i ∈ s, u i N) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    simpa only [sub_self] using const_diff_small 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact add_small (h i) ih

/-- An exact polynomial relation forces the same polynomial at the
truncated values to decay faster than every fixed exponential scale. -/
theorem fast_zero (x y : ℝ) (X Y : ℕ → ℝ) (hx : Small (fun N => x - X N))
    (hy : Small (fun N => y - Y N)) (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℤ)
    (hz : (∑ r ∈ s, (p r : ℝ) * (x ^ r.1 * y ^ r.2)) = 0) :
    Small (fun N => ∑ r ∈ s, (p r : ℝ) * (X N ^ r.1 * Y N ^ r.2)) := by
  let u (r : ℕ × ℕ) (N : ℕ) :=
    (p r : ℝ) * (x ^ r.1 * y ^ r.2) - (p r : ℝ) * (X N ^ r.1 * Y N ^ r.2)
  have hu (r : ℕ × ℕ) : Small (u r) :=
    mul_diff_small (X := fun _ => (p r : ℝ)) (Y := fun N => X N ^ r.1 * Y N ^ r.2)
      (const_diff_small (p r : ℝ))
      (mul_diff_small (X := fun N => X N ^ r.1) (Y := fun N => Y N ^ r.2)
        (pow_diff_small hx r.1) (pow_diff_small hy r.2))
  intro M
  filter_upwards [sum_small s u hu M] with N hN
  simpa only [u, sum_sub_distrib, hz, zero_sub, abs_neg] using hN

/-- The sum of the absolute errors over a fixed finite set of monomials
retains the same decay. -/
theorem monomial_errors (x y : ℝ) (X Y : ℕ → ℝ) (hx : Small (fun N => x - X N))
    (hy : Small (fun N => y - Y N)) (s : Finset (ℕ × ℕ)) :
    Small (fun N => ∑ r ∈ s, |x ^ r.1 * y ^ r.2 - X N ^ r.1 * Y N ^ r.2|) := by
  apply sum_small s (fun r N => |x ^ r.1 * y ^ r.2 - X N ^ r.1 * Y N ^ r.2|)
  intro r M
  have h := mul_diff_small (X := fun N => X N ^ r.1) (Y := fun N => Y N ^ r.2)
    (pow_diff_small hx r.1) (pow_diff_small hy r.2)
  simpa only [abs_abs] using h M

end Seam

#print axioms Seam.fast_zero
end
end SourceFast


section SourceUniform
/-! # Uniform substitution error for bounded-height polynomials -/

open Filter Finset
noncomputable section
namespace Seam

/-- All coefficients may vary with N. The support is fixed independently
of N, and a single extra power of 10^(scale N) pays for their height. -/
theorem uniform_small (x y : ℝ) (X Y : ℕ → ℝ)
    (hx : Small (fun N => x - X N)) (hy : Small (fun N => y - Y N))
    (s : Finset (ℕ × ℕ)) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ × ℕ → ℤ, (∀ r ∈ s, (p r).natAbs ≤ 10^scale N) →
      |(∑ r ∈ s, (p r : ℝ) * (x ^ r.1 * y ^ r.2)) -
        ∑ r ∈ s, (p r : ℝ) * (X N ^ r.1 * Y N ^ r.2)| ≤
        1 / (10:ℝ)^(M * scale N) := by
  filter_upwards [monomial_errors x y X Y hx hy s (M + 1)] with N hN
  intro p hp
  let err (r : ℕ × ℕ) := x ^ r.1 * y ^ r.2 - X N ^ r.1 * Y N ^ r.2
  have hs : (∑ r ∈ s, |err r|) ≤ 1 / (10 : ℝ)^((M+1) * scale N) :=
    (le_abs_self _).trans hN
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ s).trans ?_
  calc
    _ ≤ (10 : ℝ)^scale N * (∑ r ∈ s, |err r|) := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro r hr
      rw [← mul_sub, abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hp r hr
    _ ≤ (10 : ℝ)^scale N * (1 / 10^((M+1) * scale N)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      rw [add_mul, one_mul, pow_add]
      field_simp

end Seam

#print axioms Seam.uniform_small
end
end SourceUniform


section SourceApprox
open Filter Topology Finset
noncomputable section
namespace Seam
open Digital.Blocks

private def blocks (m k : ℕ) : ℝ :=
  (blockPrefix (fun n => (n:ℚ)^(m+1))
    (threshold 10 (m+1) (by omega)) 10 k : ℝ)

private def corr (m : ℕ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ h ∈ range (k+1), u h / (10:ℝ)^len m h

/-- The geometric step leaves enough slack for the correction at the next boundary. -/
private theorem corr_tail (m : ℕ) (u : ℕ → ℝ)
    (hl : StrictMono (len m)) (hu : ∀ h, |u h| ≤ 100)
    (t k : ℕ) (ht : t ≤ k) :
    |corr m u k - corr m u t| + 1000 / (10:ℝ)^len m k ≤ 1000 / (10:ℝ)^len m t := by
  induction k, ht using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have hdiff : |corr m u (k+1) - corr m u k| ≤ 100 / (10:ℝ)^len m (k+1) := by
      have hstep : corr m u (k+1) =
          corr m u k + u (k+1) / (10:ℝ)^len m (k+1) :=
        sum_range_succ (fun h => u h / (10:ℝ)^len m h) (k+1)
      rw [hstep, add_sub_cancel_left, abs_div, abs_of_pos (by positivity : (0:ℝ) < 10^len m (k+1))]
      exact div_le_div_of_nonneg_right (hu _) (by positivity)
    have hg : 1100 / (10:ℝ)^len m (k+1) ≤ 1000 / (10:ℝ)^len m k := by
      have hs : len m k + 1 ≤ len m (k+1) := hl (Nat.lt_succ_self _)
      calc
        _ ≤ 1100 / (10:ℝ)^(len m k + 1) :=
          div_le_div₀ (by norm_num) le_rfl (by positivity) (pow_le_pow_right₀ (by norm_num) hs)
        _ ≤ _ := by rw [pow_succ]; field_simp; norm_num
    have htr := abs_sub_le (corr m u (k+1)) (corr m u k) (corr m u t)
    rw [show (1100:ℝ) = 100 + 1000 by norm_num, add_div] at hg
    linarith only [htr, hdiff, ih, hg]

private theorem prefix_tail (m : ℕ) (u : ℕ → ℝ)
    (hl : StrictMono (len m)) (hu : ∀ h, |u h| ≤ 100)
    (he : ∀ k, |blocks m k - corr m u k| ≤ 100 / (10:ℝ)^len m k)
    (t k : ℕ) (ht : t ≤ k) :
    |blocks m k - corr m u t| ≤ 1000 / (10:ℝ)^len m t := by
  have htr := abs_sub_le (blocks m k) (corr m u k) (corr m u t)
  have h := corr_tail m u hl hu t k ht
  have hp : 100 / (10:ℝ)^len m k ≤ 1000 / 10^len m k :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith only [he k, htr, h, hp]

private theorem conv_of (m : ℕ) (u : ℕ → ℝ)
    (hl : StrictMono (len m)) (hu : ∀ h, |u h| ≤ 100)
    (he : ∀ k, |blocks m k - corr m u k| ≤ 100 / (10:ℝ)^len m k) :
    Tendsto (blocks m) atTop (𝓝 (decimal m)) := by
  refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have ht : Tendsto (fun t => 2000 / (10:ℝ)^len m t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 10)).comp hl.tendsto_atTop)
  obtain ⟨t, hsmall⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  change 2000 / (10:ℝ)^len m t < ε at hsmall
  refine ⟨t, ?_⟩
  intro k hk l hₗ
  rw [Real.dist_eq]
  have htr := abs_sub_le (blocks m k) (corr m u t) (blocks m l)
  rw [abs_sub_comm (corr m u t)] at htr
  rw [show (2000:ℝ) = 1000 + 1000 by norm_num, add_div] at hsmall
  linarith only [htr, hsmall, prefix_tail m u hl hu he t k hk, prefix_tail m u hl hu he t l hₗ]

private theorem approx_of (m : ℕ) (u : ℕ → ℝ)
    (hl : StrictMono (len m)) (hu : ∀ h, |u h| ≤ 100)
    (he : ∀ k, |blocks m k - corr m u k| ≤ 100 / (10:ℝ)^len m k)
    (hw : ∀ M : ℕ, ∀ᶠ N : ℕ in atTop, M * scale N ≤ len m (4*N)) :
    Small (fun N => decimal m - atCut u m N) := by
  intro M
  filter_upwards [hw (M+1), eventually_ge_atTop 3] with N hN h3
  have hscale : 3 ≤ scale N := h3.trans (Nat.le_mul_of_pos_right _ (by positivity))
  rw [Nat.succ_mul] at hN
  have hh : M * scale N + 3 ≤ len m (4*N) := by omega
  have hcut : atCut u m N = corr m u (4*N) :=
    Fin.sum_univ_eq_sum_range (fun h => u h / (10:ℝ)^len m h) _
  rw [hcut]
  calc
    _ ≤ 1000 / (10:ℝ)^len m (4*N) := by
      apply le_of_tendsto (((conv_of m u hl hu he).sub tendsto_const_nhds).abs)
      filter_upwards [eventually_ge_atTop (4*N)] with k hk
      exact prefix_tail m u hl hu he (4*N) k hk
    _ ≤ 1000 / (10:ℝ)^(M * scale N + 3) :=
      div_le_div₀ (by norm_num) le_rfl (by positivity) (pow_le_pow_right₀ (by norm_num) hh)
    _ = 1 / (10:ℝ)^(M * scale N) := by rw [pow_add]; field_simp; norm_num

/-- Finite concatenations at complete width boundaries converge to the chosen real. -/
theorem conv (m : ℕ) (hm : m ≤ 1) :
    Tendsto (fun k => (Digital.Blocks.blockPrefix (fun n => (n:ℚ)^(m+1))
      (Digital.Blocks.threshold 10 (m+1) (by omega)) 10 k : ℝ)) atTop (𝓝 (decimal m)) :=
  conv_of m (coeff m) (len_strict m hm) (coeff_bound m hm) (prefix_error m hm)

/-- At width 4N the correction error beats every fixed power of the working scale. -/
theorem approx (m : ℕ) (hm : m ≤ 1) :
    Small (fun N => decimal m - atCut (coeff m) m N) :=
  approx_of m (coeff m) (len_strict m hm) (coeff_bound m hm) (prefix_error m hm)
    (width_huge m hm)

end Seam

#print axioms Seam.conv
#print axioms Seam.approx
end
end SourceApprox


section SourceChoice
/-!
# Choosing a scale for a height bound

The first admissible decimal scale is either the initial scale dictated by L
or at most twenty times the height threshold. The additive one in the
final bound also covers height zero.
-/
namespace Seam

private lemma step_bound (n : ℕ) (hn : 1 ≤ n) :
    scale (n+1) ≤ 20 * scale n := by
  unfold scale
  rw [pow_succ]
  calc
    _ ≤ (2*n) * (10^n * 10) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem choose_scale (ε : ℝ) (hε : 0 < ε) (L : ℕ) :
    ∃ K : ℕ, ∀ H : ℕ, ∃ N : ℕ, L ≤ N ∧ (H : ℝ) ≤ ε * (scale N : ℝ) ∧
      scale N ≤ K * (H+1) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hm : 1 ≤ ε * (M : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp hM).le
  refine ⟨scale (L+1) + 20*M, ?_⟩
  intro H
  have hex : ∃ n : ℕ, L+1 ≤ n ∧ M*H ≤ scale n := by
    let n := L+1 + M*H
    refine ⟨n, by unfold n; omega, ?_⟩
    have hle : M*H ≤ n := by unfold n; omega
    exact hle.trans (Nat.le_mul_of_pos_right n (by positivity))
  let n := Nat.find hex
  have hs : L+1 ≤ n ∧ M*H ≤ scale n := Nat.find_spec hex
  refine ⟨n, by omega, ?_, ?_⟩
  · calc
      (H : ℝ) = 1 * H := by rw [one_mul]
      _ ≤ ε * (M:ℝ) * H := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = ε * (↑(M*H) : ℝ) := by rw [Nat.cast_mul, mul_assoc]
      _ ≤ ε * (scale n : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hs.2) hε.le
  · by_cases he : n = L+1
    · rw [he]
      exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega))
    have hprev : scale (n-1) < M*H := by
      by_contra! hge
      exact Nat.find_min hex (show n-1 < n by omega) ⟨by omega, hge⟩
    calc
      scale n = scale ((n-1)+1) := by rw [Nat.sub_add_cancel (by omega)]
      _ ≤ 20 * scale (n-1) := step_bound _ (by omega)
      _ ≤ 20 * (M*H) := Nat.mul_le_mul_left _ hprev.le
      _ = 20*M*H := by rw [mul_assoc]
      _ ≤ _ := Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_succ _)

end Seam

#print axioms Seam.choose_scale
end SourceChoice


section SourceLeading
/-! Transfer the finite-word estimate to the real numbers at a scale
proportional to the number of digits allowed in each coefficient. -/
open Filter Topology Finset
noncomputable section
namespace Seam

private theorem transfer {q f M n : ℕ} (hq : q ≤ 10^n)
    (hf : f ≤ M * n) (hn : 0 < n) {a b : ℝ}
    (hb : 1 / (2 * (q : ℝ) * 10^f) ≤ |b|) (hq0 : 0 < q)
    (he : |a - b| ≤ 1 / (10 : ℝ)^((M+2)*n)) :
    1 / (10:ℝ)^((M+2)*n) ≤ |a| := by
  have hd : 4 * (q:ℝ) * 10^f ≤ (10:ℝ)^((M+2)*n) := by
    calc
      _ ≤ (10:ℝ)^n * 10^n * 10^(M*n) := by
        have h₁ : (4:ℝ) ≤ 10^n := by
          exact le_trans (by norm_num : (4:ℝ) ≤ 10^1) (pow_le_pow_right₀ (by norm_num) hn)
        have h₂ : (q:ℝ) ≤ 10^n := by exact_mod_cast hq
        gcongr; norm_num
      _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring
  have h : 2 * (1 / (10 : ℝ)^((M+2)*n)) ≤ |b| := by
    apply le_trans _ hb
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith [abs_sub_abs_le_abs_sub b a, abs_sub_comm a b]

theorem leading_estimate (s : Finset (ℕ × ℕ)) (t : ℕ × ℕ)
    (ht : t ∈ s) (hord : ∀ r ∈ s, Before r t) :
    ∃ K : ℕ, ∀ (H : ℕ) (p : ℕ × ℕ → ℤ),
      (∀ r ∈ s, (p r).natAbs ≤ 10^H) → 0 < p t * (-1:ℤ)^degree t →
      1 / (10:ℝ)^(K * (H+1)) ≤
        |∑ r ∈ s, (p r:ℝ) * (decimal 0 ^ r.1 * decimal 1 ^ r.2)| := by
  let d := s.sup degree
  have hd : ∀ r ∈ s, degree r ≤ d := fun _ hr => Finset.le_sup hr
  obtain ⟨δ,hδ,hδ1,hsep⟩ := clearance s t hord d
  obtain ⟨M, htgt⟩ := target_bound t
  have herr := uniform_small _ _ _ _ (approx 0 (by decide)) (approx 1 (by decide)) s (M+2)
  have hcost := cost_small s.card d 1 1 (by norm_num)
  obtain ⟨L,hL⟩ := eventually_atTop.1
    (hsep.and (htgt.and (herr.and (hcost.and (eventually_ge_atTop (degree t + 1))))))
  obtain ⟨J, hJ⟩ := choose_scale δ hδ L
  refine ⟨(M+2)*J, ?_⟩
  intro H p hp hp'
  obtain ⟨N,hn,hH,hu⟩ := hJ H
  obtain ⟨hw, hf, he, hc, hN⟩ := hL N hn
  have hs : H ≤ scale N := by
    exact_mod_cast hH.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ1)
  have hq : rowDen N ^ d ≤ 10^(scale N) := by
    apply (den_log N d).trans
    rw [one_mul] at hc
    have : cost s.card d 1 N < scale N := by exact_mod_cast hc
    exact Nat.pow_le_pow_right (by decide) (by unfold cost at this; omega)
  have hl := partial_lower s p t ht hp' N d H hN hd hp (hw H hH)
  have he' := he p fun r hr => (hp r hr).trans (Nat.pow_le_pow_right (by decide) hs)
  have hsn : 0 < scale N := Nat.mul_pos (by omega : 0 < N) (by positivity)
  refine le_trans ?_ (transfer hq hf hsn hl (pow_pos (common_pos _) _) he')
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ hu

end Seam
#print axioms Seam.leading_estimate
end
end SourceLeading


section SourceMeasure
noncomputable section
open Finset
namespace Seam
def PolyBound (x y : ℝ) : Prop :=
  ∀ s : Finset (ℕ × ℕ), ∃ K : ℕ, ∀ (H : ℕ) (p : ℕ × ℕ → ℤ),
    (∀ r ∈ s, (p r).natAbs ≤ 10^H) → (∃ r ∈ s, p r ≠ 0) →
    1 / (10:ℝ)^(K * (H+1)) ≤ |∑ r ∈ s, (p r : ℝ) * (x ^ r.1 * y ^ r.2)|
end Seam
end
end SourceMeasure


section SourceNormal
/-!
# Uniform bounds without a prescribed leading monomial

First handle a fixed nonempty support, allowing either sign of the leading
coefficient. Take the maximum cost over all subsupports of a given finite set.
-/

open Finset
noncomputable section
namespace Seam

def LeadingBound (x y : ℝ) : Prop :=
  ∀ (s : Finset (ℕ × ℕ)) (t : ℕ × ℕ), t ∈ s → (∀ r ∈ s, Before r t) →
    ∃ K : ℕ, ∀ (H : ℕ) (p : ℕ × ℕ → ℤ),
      (∀ r ∈ s, (p r).natAbs ≤ 10^H) → 0 < p t * (-1:ℤ)^degree t →
      1 / (10:ℝ)^(K * (H+1)) ≤ |∑ r ∈ s, (p r:ℝ) * (x^r.1 * y^r.2)|

private lemma maximal_term {s : Finset (ℕ × ℕ)} (hs : s.Nonempty) :
    ∃ t ∈ s, ∀ r ∈ s, Before r t := by
  obtain ⟨u, hu, hmax⟩ := s.exists_max_image Prod.snd hs
  let a := s.filter (fun r => r.2 = u.2)
  have ha : a.Nonempty := ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨t, ht, htop⟩ := a.exists_max_image Prod.fst ha
  obtain ⟨hts, hte⟩ := mem_filter.mp ht
  refine ⟨t, hts, fun r hr => ?_⟩
  rw [Before, Prod.lex_def]
  change r.2 < t.2 ∨ r.2 = t.2 ∧ r.1 ≤ t.1
  rw [hte]
  rcases lt_or_eq_of_le (hmax r hr) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, htop r (mem_filter.mpr ⟨hr, h⟩)⟩

private lemma exact_support (x y : ℝ) (h : LeadingBound x y) (s : Finset (ℕ × ℕ)) :
    ∃ K : ℕ, s.Nonempty → ∀ (H : ℕ) (p : ℕ × ℕ → ℤ),
      (∀ r ∈ s, (p r).natAbs ≤ 10^H) → (∀ r ∈ s, p r ≠ 0) →
      1 / (10:ℝ)^(K * (H+1)) ≤ |∑ r ∈ s, (p r:ℝ) * (x^r.1 * y^r.2)| := by
  by_cases hs : s.Nonempty
  · obtain ⟨t, ht, htop⟩ := maximal_term hs
    obtain ⟨K, hK⟩ := h s t ht htop
    refine ⟨K, fun _ H p hp hn => ?_⟩
    have hne : p t * (-1 : ℤ)^degree t ≠ 0 :=
      mul_ne_zero (hn t ht) (pow_ne_zero _ (by decide))
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hneg' := hK H (fun r => -p r)
        (fun r hr => by simpa only [Int.natAbs_neg] using hp r hr)
        (by rwa [neg_mul, neg_pos])
      simpa only [Int.cast_neg, neg_mul, sum_neg_distrib, abs_neg] using hneg'
    · exact hK H p hp hpos
  · exact ⟨0, fun h' => (hs h').elim⟩

theorem to_bound (x y : ℝ) (h : LeadingBound x y) : PolyBound x y := by
  classical
  choose K hK using exact_support x y h
  intro s
  refine ⟨s.powerset.sup K, fun H p hp hne => ?_⟩
  let a := s.filter (fun r => p r ≠ 0)
  have ha : a.Nonempty := by
    obtain ⟨r, hr, hrp⟩ := hne
    exact ⟨r, mem_filter.mpr ⟨hr, hrp⟩⟩
  have hsub : a ⊆ s := filter_subset _ _
  have hcost : K a ≤ s.powerset.sup K := le_sup (mem_powerset.mpr hsub)
  have heq : (∑ r ∈ a, (p r : ℝ) * (x^r.1 * y^r.2)) =
      ∑ r ∈ s, (p r : ℝ) * (x^r.1 * y^r.2) := by
    refine sum_subset hsub fun r hr hnot => ?_
    have hz : p r = 0 := by
      by_contra hnr
      exact hnot (mem_filter.mpr ⟨hr, hnr⟩)
    simp [hz]
  rw [← heq]
  refine le_trans ?_ (hK a ha H p (fun r hr => hp r (hsub hr))
    (fun _ hr => (mem_filter.mp hr).2))
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hcost))

end Seam

#print axioms Seam.to_bound
end
end SourceNormal


section SourceAlgebra
/-!
# From signed leading coefficients to algebraic independence

Evaluate an integer polynomial by reading the two coordinates of each exponent
vector. Choose the lexicographically largest pair, prioritizing the second
coordinate, and reverse the sign of all coefficients if needed. Finally extend
scalars from the integers to the rationals and to their algebraic closure.
-/

open Finset MvPolynomial
noncomputable section
namespace Seam

private def powersOf (v : Fin 2 →₀ ℕ) : ℕ × ℕ := (v 0, v 1)

private def pairIndex (r : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![r.1, r.2]

private lemma pairIndex_powersOf (v : Fin 2 →₀ ℕ) :
    pairIndex (powersOf v) = v := by
  apply Finsupp.equivFunOnFinite.injective
  rw [pairIndex, Equiv.apply_symm_apply]
  funext i
  fin_cases i <;> rfl

private lemma powersOf_injective : Function.Injective powersOf :=
  Function.LeftInverse.injective (g := pairIndex) pairIndex_powersOf

private lemma leading_pair {s : Finset (ℕ × ℕ)} (hs : s.Nonempty) :
    ∃ t ∈ s, ∀ r ∈ s, Before r t := by
  obtain ⟨u, hu, hmax⟩ := s.exists_max_image Prod.snd hs
  let a := s.filter (fun r => r.2 = u.2)
  have ha : a.Nonempty := ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨t, ht, htop⟩ := a.exists_max_image Prod.fst ha
  obtain ⟨hts, hte⟩ := mem_filter.mp ht
  refine ⟨t, hts, fun r hr => ?_⟩
  rw [Before, Prod.lex_def]
  change r.2 < t.2 ∨ r.2 = t.2 ∧ r.1 ≤ t.1
  rw [hte]
  rcases lt_or_eq_of_le (hmax r hr) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, htop r (mem_filter.mpr ⟨hr, h⟩)⟩

private lemma pair_eval (x y : ℝ) (P : MvPolynomial (Fin 2) ℤ) :
    aeval ![x,y] P =
      ∑ r ∈ P.support.image powersOf,
        (P.coeff (pairIndex r) : ℝ) * (x ^ r.1 * y ^ r.2) := by
  rw [Finset.sum_image powersOf_injective.injOn]
  conv_lhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    pairIndex_powersOf, algebraMap_int_eq]
  rfl

/-- A nonvanishing test on sign-normalized integer supports suffices for
algebraic independence over the rationals. -/
theorem to_indep (x y : ℝ)
    (h : ∀ (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℤ) (t : ℕ × ℕ),
      t ∈ s → (∀ r ∈ s, Before r t) → 0 < p t * (-1 : ℤ)^(degree t) →
      (∑ r ∈ s, (p r : ℝ) * (x ^ r.1 * y ^ r.2)) ≠ 0) :
    AlgebraicIndependent ℚ ![x,y] := by
  classical
  have : Algebra.IsAlgebraic ℤ ℚ :=
    ⟨fun z => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℚ).mpr (.of_finite ℚ z)⟩
  apply AlgebraicIndependent.extendScalars (R := ℤ)
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  let s := P.support.image powersOf
  let p := fun r => P.coeff (pairIndex r)
  obtain ⟨t, ht, htop⟩ := leading_pair
    ((MvPolynomial.support_nonempty.mpr hne).image powersOf)
  have hpt : p t ≠ 0 := by
    obtain ⟨v, hv, hv'⟩ := mem_image.mp ht
    rw [← hv']
    dsimp only [p]
    rw [pairIndex_powersOf]
    exact MvPolynomial.mem_support_iff.mp hv
  have hz : (∑ r ∈ s, (p r : ℝ) * (x ^ r.1 * y ^ r.2)) = 0 :=
    (pair_eval x y P).symm.trans hP
  have hs : p t * (-1 : ℤ)^(degree t) ≠ 0 :=
    mul_ne_zero hpt (pow_ne_zero _ (by decide))
  rcases lt_or_gt_of_ne hs with hn | hp
  · apply h s (fun r => -p r) t ht htop
    · rwa [neg_mul, neg_pos]
    · simp only [Int.cast_neg, neg_mul, sum_neg_distrib, hz, neg_zero]
  · exact h s p t ht htop hp hz

/-- The same test allows arbitrary real algebraic coefficients. -/
theorem to_indep_algebraic (x y : ℝ)
    (h : ∀ (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℤ) (t : ℕ × ℕ),
      t ∈ s → (∀ r ∈ s, Before r t) → 0 < p t * (-1 : ℤ)^(degree t) →
      (∑ r ∈ s, (p r : ℝ) * (x ^ r.1 * y ^ r.2)) ≠ 0) :
    AlgebraicIndependent (algebraicClosure ℚ ℝ) ![x,y] :=
  (to_indep x y h).algebraicClosure

end Seam

#print axioms Seam.to_indep
#print axioms Seam.to_indep_algebraic
end
end SourceAlgebra


section SourceTriple
/-!
# Polynomial coefficients for three-variable algebraic independence

Regroup integer polynomials by the exponents of the first two variables.
The remaining univariate polynomials are evaluated at the third number.
-/

open Finset MvPolynomial
noncomputable section
namespace Seam

private abbrev TriPoly := MvPolynomial (Fin 3) ℤ
private abbrev TwoPoly := MvPolynomial (Fin 2) (Polynomial ℤ)

private def regroup : TriPoly →+* TwoPoly :=
  (aeval ![X 0, X 1, C Polynomial.X]).toRingHom

private def evalGrouped {R : Type} [CommRing R] (x y z : R) :
    TwoPoly →+* R :=
  MvPolynomial.eval₂Hom (Polynomial.aeval z).toRingHom ![x,y]

private lemma regroup_apply {R : Type} [CommRing R] (x y z : R) :
    (evalGrouped x y z).comp regroup =
      (aeval (R := ℤ) ![x,y,z]).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro n
    exact DFunLike.congr_fun (RingHom.ext_int
      (((evalGrouped x y z).comp regroup).comp C)
      ((aeval (R := ℤ) ![x,y,z]).toRingHom.comp C)) n
  · intro i
    fin_cases i <;> simp [regroup, evalGrouped]

private lemma ungroup : (evalGrouped (X 0 : TriPoly) (X 1) (X 2)).comp regroup =
    RingHom.id TriPoly := by
  rw [regroup_apply]
  apply MvPolynomial.ringHom_ext
  · intro n
    exact DFunLike.congr_fun (RingHom.ext_int
      ((aeval (R := ℤ) ![(X 0 : TriPoly), X 1, X 2]).toRingHom.comp C)
      ((RingHom.id TriPoly).comp C)) n
  · intro i
    fin_cases i <;> simp

private lemma regroup_ne_zero {P : TriPoly} (hP : P ≠ 0) : regroup P ≠ 0 := by
  intro h
  have h' := DFunLike.congr_fun ungroup P
  rw [RingHom.comp_apply, h, map_zero, RingHom.id_apply] at h'
  exact hP h'.symm

private def expPair (v : Fin 2 →₀ ℕ) : ℕ × ℕ := (v 0, v 1)

private def pairVars (r : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![r.1, r.2]

private lemma pairVars_expPair (v : Fin 2 →₀ ℕ) :
    pairVars (expPair v) = v := by
  apply Finsupp.equivFunOnFinite.injective
  rw [pairVars, Equiv.apply_symm_apply]
  funext i
  fin_cases i <;> rfl

private lemma expPair_injective : Function.Injective expPair :=
  Function.LeftInverse.injective (g := pairVars) pairVars_expPair

private lemma evalGrouped_sum (x y z : ℝ) (Q : TwoPoly) :
    evalGrouped x y z Q =
      ∑ r ∈ Q.support.image expPair,
        Polynomial.aeval z (Q.coeff (pairVars r)) * (x ^ r.1 * y ^ r.2) := by
  rw [Finset.sum_image expPair_injective.injOn]
  conv_lhs => rw [Q.as_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [evalGrouped, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_two, pairVars_expPair]
  rfl

/-- Nonvanishing with polynomial coefficients evaluated at the third number
implies algebraic independence of the triple. -/
theorem to_triple (x y z : ℝ)
    (h : ∀ (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → Polynomial ℤ),
      (∃ r ∈ s, p r ≠ 0) →
      (∑ r ∈ s, (Polynomial.aeval z (p r) : ℝ) * (x^r.1 * y^r.2)) ≠ 0) :
    AlgebraicIndependent ℚ ![x,y,z] := by
  classical
  have : Algebra.IsAlgebraic ℤ ℚ :=
    ⟨fun w => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℚ).mpr (.of_finite ℚ w)⟩
  apply AlgebraicIndependent.extendScalars (R := ℤ)
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  let Q := regroup P
  obtain ⟨v,hv⟩ := MvPolynomial.support_nonempty.mpr (regroup_ne_zero hne)
  have hw : ∃ r ∈ Q.support.image expPair, Q.coeff (pairVars r) ≠ 0 := by
    refine ⟨expPair v, mem_image_of_mem _ hv, ?_⟩
    rw [pairVars_expPair]
    exact MvPolynomial.mem_support_iff.mp hv
  apply h (Q.support.image expPair) (fun r => Q.coeff (pairVars r)) hw
  rw [← evalGrouped_sum]
  exact (DFunLike.congr_fun (regroup_apply x y z) P).trans hP

/-- The same test works over the field of real algebraic numbers. -/
theorem to_triple_algebraic (x y z : ℝ)
    (h : ∀ (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → Polynomial ℤ),
      (∃ r ∈ s, p r ≠ 0) →
      (∑ r ∈ s, (Polynomial.aeval z (p r) : ℝ) * (x^r.1 * y^r.2)) ≠ 0) :
    AlgebraicIndependent (algebraicClosure ℚ ℝ) ![x,y,z] :=
  (to_triple x y z h).algebraicClosure

end Seam

#print axioms Seam.to_triple
#print axioms Seam.to_triple_algebraic
end
end SourceTriple


section SourceClearLiouville
open Finset Polynomial
noncomputable section
namespace Seam

/-- One common power of the denominator clears the whole finite family.
The bound and the construction also work for the zero polynomial. -/
theorem clear_poly (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → Polynomial ℤ) :
    ∃ d : ℕ, ∀ (a : ℤ) (b : ℕ), 0 < b → ∃ P : ℕ × ℕ → ℤ, ∀ r ∈ s,
      (P r : ℝ) = (b : ℝ)^d * ((Polynomial.aeval ((a:ℝ) / b)) (p r) : ℝ) := by
  let d := s.sup (fun r => (p r).natDegree)
  refine ⟨d, ?_⟩
  intro a b hb
  refine ⟨fun r => ∑ i ∈ range ((p r).natDegree + 1),
    (p r).coeff i * a^i * (b:ℤ)^(d-i), ?_⟩
  intro r hr
  have hd : (p r).natDegree ≤ d := Finset.le_sup (f := fun r => (p r).natDegree) hr
  rw [Int.cast_sum, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hid : i ≤ d := (Nat.le_of_lt_succ (mem_range.mp hi)).trans hd
  rw [zsmul_eq_mul, div_pow, div_eq_mul_inv]
  push_cast
  rw [pow_sub₀ (b:ℝ) (by positivity) hid]
  ring

end Seam

#print axioms Seam.clear_poly
end
end SourceClearLiouville


section SourceLocalLip
/-! Local control of the effect of a rational approximation in the last variable. -/
namespace Seam

theorem local_lip (x y z : ℝ) (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → Polynomial ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t-z| < ε →
      |(∑ r ∈ s, ((Polynomial.aeval t) (p r) : ℝ) * (x^r.1*y^r.2)) -
        (∑ r ∈ s, ((Polynomial.aeval z) (p r) : ℝ) * (x^r.1*y^r.2))| ≤ C * |t-z| := by
  let F := fun t : ℝ => ∑ r ∈ s, ((Polynomial.aeval t) (p r) : ℝ) * (x^r.1*y^r.2)
  have hd : DifferentiableAt ℝ F z := by
    exact DifferentiableAt.fun_sum (A := fun r : ℕ × ℕ => fun t : ℝ =>
      ((Polynomial.aeval t) (p r) : ℝ) * (x^r.1*y^r.2))
      (fun r _ => (p r).differentiableAt_aeval.mul_const _)
  obtain ⟨C,hC⟩ := hd.isBigO_sub.bound
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp hC
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ε, hε, ?_⟩
  intro t ht
  have hb := h (y := t) (by rwa [Real.dist_eq])
  simp only [Real.norm_eq_abs] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (abs_nonneg _))

end Seam

#print axioms Seam.local_lip
end SourceLocalLip


section SourceLiouville
/-!
# Adjoining a Liouville number to a pair with a power-law polynomial bound

A rational approximant with denominator b gives, after clearing b^d,
integer coefficients of size at most b^(d+1). We apply the two-variable
measure at the next decimal power and absorb the loss into b^((d+3)*K).
-/

noncomputable section
namespace Seam
open Filter Finset Topology Polynomial

private theorem choose_height (K d b : ℕ) (hb : 10 ≤ b) :
    ∃ H : ℕ, b^(d+1) ≤ 10^H ∧ (10:ℝ)^(K*(H+1)) ≤ (b:ℝ)^((d+3)*K) := by
  let H := Nat.log 10 (b^(d+1)) + 1
  refine ⟨H, (Nat.lt_pow_succ_log_self (by decide : 1 < 10) _).le, ?_⟩
  have hb0 : 0 < b := by omega
  have h10 : 10^(H+1) ≤ b^(d+3) := by
    unfold H
    rw [pow_succ, pow_succ, show d+3 = (d+1)+2 by omega, pow_add b (d+1) 2, sq, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_log_le_self 10 (by positivity)) hb) hb
  rw [Nat.mul_comm K, pow_mul, pow_mul (b:ℝ)]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h10) _

private theorem approximate_near (z : ℝ) (hz : Liouville z) (A : ℝ) (n : ℕ)
    (P : ℝ → Prop) (hP : ∀ᶠ t in 𝓝 z, P t) :
    ∃ (a : ℤ) (b : ℕ), 10 ≤ b ∧ A ≤ (b:ℝ) ∧ P ((a:ℝ)/b) ∧
      |(a:ℝ)/b-z| < 1 / (b:ℝ)^(n+1) := by
  obtain ⟨ε, hε, hP'⟩ := Metric.eventually_nhds_iff.mp hP
  obtain ⟨N, hN⟩ := exists_nat_gt (max A (1/ε))
  obtain ⟨b, ⟨a, _, ha⟩, hb, hb'⟩ := ((hz.frequently_exists_num (n+1)).and_eventually
    ((eventually_ge_atTop 10).and (eventually_ge_atTop N))).exists
  have hb0 : 0 < b := by omega
  have hA := max_lt_iff.mp (hN.trans_le (Nat.cast_le.mpr hb' : (N:ℝ) ≤ b))
  rw [abs_sub_comm] at ha
  refine ⟨a, b, hb, hA.1.le, hP' ?_, ha⟩
  rw [Real.dist_eq]
  refine ha.trans (lt_of_le_of_lt ?_ ((one_div_lt (by positivity : 0 < (b:ℝ)) hε).mpr hA.2))
  apply one_div_le_one_div_of_le (by positivity)
  simpa only [pow_one] using pow_le_pow_right₀
    (by exact_mod_cast (show 1 ≤ b by omega) : 1 ≤ (b:ℝ)) (by omega : 1 ≤ n+1)

private theorem coeff_near (z : ℝ) (hz : Liouville z) (s : Finset (ℕ × ℕ))
    (p : ℕ × ℕ → Polynomial ℤ) (r₀ : ℕ × ℕ) (hp : p r₀ ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t in 𝓝 z, aeval t (p r₀) ≠ 0 ∧
      ∀ r ∈ s, |aeval t (p r)| ≤ A := by
  let f := fun r => |aeval z (p r)| + 1
  have hf (r : ℕ × ℕ) (_ : r ∈ s) : 0 ≤ f r := by unfold f; positivity
  refine ⟨∑ r ∈ s, f r, sum_nonneg hf, ?_⟩
  have hn : aeval z (p r₀) ≠ 0 := fun he => hz.transcendental ⟨p r₀, hp, he⟩
  have hne : ∀ᶠ t in 𝓝 z, aeval t (p r₀) ≠ 0 :=
    ((p r₀).continuousAt_aeval (a := z)).tendsto.eventually_ne hn
  apply hne.and
  apply s.finite_toSet.eventually_all.mpr
  intro r hr
  have hlt : |aeval z (p r)| < f r := by unfold f; linarith
  have ht : ∀ᶠ t in 𝓝 z, |aeval t (p r)| < f r :=
    ((p r).continuousAt_aeval (a := z)).tendsto.abs.eventually_lt_const hlt
  exact ht.mono fun _ h => h.le.trans (single_le_sum hf hr)

private theorem budget (b : ℕ) (hb : 0 < b) (d k : ℕ) (C w e : ℝ) (hc : C ≤ b)
    (hwe : |w| ≤ C * |e|) (he : |e| < 1 / (b:ℝ)^(d+k+1)) :
    |(b:ℝ)^d * w| < 1 / (b:ℝ)^k := by
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (b:ℝ)^d)]
  calc
    _ ≤ (b:ℝ)^d * ((b:ℝ) * |e|) :=
      mul_le_mul_of_nonneg_left (hwe.trans
        (mul_le_mul_of_nonneg_right hc (abs_nonneg _))) (by positivity)
    _ < (b:ℝ)^d * ((b:ℝ) * (1 / (b:ℝ)^(d+k+1))) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left he (by positivity)) (by positivity)
    _ = 1 / (b:ℝ)^k := by rw [pow_succ, pow_add]; field_simp

/-- An integer polynomial in x, y, z, collected with respect to x, y,
cannot vanish when (x,y) has a fixed-support measure and z is Liouville. -/
theorem liouville_poly (x y z : ℝ) (h : PolyBound x y) (hz : Liouville z)
    (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → Polynomial ℤ) (hp : ∃ r ∈ s, p r ≠ 0) :
    (∑ r ∈ s, ((Polynomial.aeval z) (p r) : ℝ) * (x^r.1*y^r.2)) ≠ 0 := by
  intro hzero
  obtain ⟨r₀, hr₀, hp₀⟩ := hp
  obtain ⟨K, hK⟩ := h s
  obtain ⟨d, hd⟩ := clear_poly s p
  obtain ⟨C, _, ε, hε, hLip⟩ := local_lip x y z s p
  obtain ⟨A, _, hA⟩ := coeff_near z hz s p r₀ hp₀
  have hnear : ∀ᶠ t in 𝓝 z, |t-z| < ε :=
    Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun _ ht => by rwa [Real.dist_eq] at ht⟩
  obtain ⟨a, b, hb, hbig, ⟨hclose, hn, hbound⟩, he⟩ :=
    approximate_near z hz (max C A) (d + (d+3)*K) _ (hnear.and hA)
  have hb0 : 0 < b := by omega
  have hC := (max_le_iff.mp hbig).1
  have hAb := (max_le_iff.mp hbig).2
  obtain ⟨P, hP⟩ := hd a b hb0
  obtain ⟨H, hH, hcost⟩ := choose_height K d b hb
  have hsize (r : ℕ × ℕ) (hr : r ∈ s) : (P r).natAbs ≤ 10^H := by
    refine le_trans ?_ hH
    have hcast : ((P r).natAbs : ℝ) ≤ (b:ℝ)^(d+1) := by
      rw [Nat.cast_natAbs, Int.cast_abs, hP r hr, abs_mul,
        abs_of_pos (by positivity : (0:ℝ) < (b:ℝ)^d), pow_succ]
      exact mul_le_mul_of_nonneg_left ((hbound r hr).trans hAb) (by positivity)
    exact_mod_cast hcast
  have hnonzero : P r₀ ≠ 0 := by
    have hpr : (P r₀ : ℝ) ≠ 0 := by
      rw [hP r₀ hr₀]
      exact mul_ne_zero (by positivity) hn
    exact_mod_cast hpr
  have hlower := hK H P hsize ⟨r₀, hr₀, hnonzero⟩
  have hmul : (∑ r ∈ s, (P r : ℝ) * (x^r.1*y^r.2)) =
      (b:ℝ)^d * ∑ r ∈ s, aeval ((a:ℝ)/b) (p r) * (x^r.1*y^r.2) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun r hr => by rw [hP r hr, mul_assoc]
  rw [hmul] at hlower
  have hsmall := hLip ((a:ℝ)/b) hclose
  rw [hzero, sub_zero] at hsmall
  exact (not_lt_of_ge ((one_div_le_one_div_of_le (by positivity) hcost).trans hlower))
    (budget b hb0 d ((d+3)*K) C _ _ hC hsmall he)

end Seam

#print axioms Seam.liouville_poly
end
end SourceLiouville


section SourceDigits
/-! Identification of the block limit with the ordinary digit concatenation. -/

open Filter Topology Finset Digital.Blocks
noncomputable section
namespace Seam

/-- Concatenate the base-ten words for 1^(m+1), 2^(m+1), ... without padding. -/
def concat (m : ℕ) : ℝ :=
  ∑' i : ℕ, (((i+1:ℕ)^(m+1) : ℕ) : ℝ) /
    (10 : ℝ)^(∑ j ∈ Finset.range (i+1), (Nat.log 10 ((j+1)^(m+1)) + 1))

private def firstTerm (m : ℕ) := threshold 10 (m+1) (by omega)
private def count (m k : ℕ) := firstTerm m k - 1
private def pos (m n : ℕ) := ∑ j ∈ range n, (Nat.log 10 ((j+1)^(m+1)) + 1)
private def term (m i : ℕ) : ℝ := (((i+1:ℕ)^(m+1) : ℕ) : ℝ) / (10:ℝ)^pos m (i+1)

private theorem first_pos (m h : ℕ) : 0 < firstTerm m h :=
  threshold_pos _ _ (by decide) (by omega) _

private theorem count_zero (m : ℕ) : count m 0 = 0 := by
  have h : firstTerm m 0 ≤ 1 := by
    unfold firstTerm
    rw [threshold_le_iff, pow_zero, one_pow]
  unfold count
  omega

private theorem count_succ (m k : ℕ) :
    count m (k+1) = count m k + (firstTerm m (k+1) - firstTerm m k) := by
  have hpos := first_pos m k
  have hmon : firstTerm m k ≤ firstTerm m (k+1) :=
    threshold_mono _ _ (by decide) (by omega) (Nat.le_succ _)
  unfold count
  omega

private theorem shift (m k j : ℕ) : count m k + j + 1 = firstTerm m k + j := by
  have hpos := first_pos m k
  unfold count
  omega

private theorem digits_in_block (m k j : ℕ)
    (hj : j < firstTerm m (k+1) - firstTerm m k) :
    Nat.log 10 ((count m k + j + 1)^(m+1)) = k := by
  rw [shift]
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · rw [← threshold_le_iff _ _ (by omega)]
    exact Nat.le_add_right _ _
  · rw [← not_le, ← threshold_le_iff _ _ (by omega)]
    change ¬firstTerm m (k+1) ≤ firstTerm m k + j
    omega

private theorem pos_in_block (m k i : ℕ)
    (hi : i ≤ firstTerm m (k+1) - firstTerm m k) :
    pos m (count m k + i) = pos m (count m k) + (k+1)*i := by
  unfold pos
  rw [sum_range_add]
  congr 1
  calc
    _ = ∑ _j ∈ range i, (k+1) := by
      apply sum_congr rfl
      intro j hj
      rw [digits_in_block m k j ((mem_range.mp hj).trans_le hi)]
    _ = (k+1)*i := by simp [Nat.mul_comm]

private theorem pos_eq_len (m k : ℕ) : pos m (count m k) = len m k := by
  induction k with
  | zero => simp [count_zero, pos, len, width]
  | succ k ih =>
    rw [count_succ, pos_in_block m k _ le_rfl, ih]
    exact (width_succ _ _).symm

private theorem prefix_digits (m k : ℕ) :
    (blockPrefix (fun n => (n:ℚ)^(m+1)) (firstTerm m) 10 k : ℝ) =
    ∑ i ∈ range (count m k), term m i := by
  induction k with
  | zero => simp [blockPrefix, count_zero]
  | succ k ih =>
    unfold blockPrefix at *
    rw [sum_range_succ, Rat.cast_add, ih, count_succ, sum_range_add]
    congr 1
    rw [sum_div, Rat.cast_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : j+1 ≤ firstTerm m (k+1) - firstTerm m k := mem_range.mp hj
    unfold term
    rw [Nat.add_assoc (count m k) j 1, pos_in_block m k (j+1) hj', pos_eq_len]
    rw [← Nat.add_assoc (count m k) j 1, shift]
    rw [pow_add (10:ℝ) (len m k), pow_mul (10:ℝ) (k+1) (j+1)]
    push_cast
    simp only [div_div, len, firstTerm]
    ring

private theorem count_large (m i : ℕ) : ∀ᶠ k : ℕ in atTop, i ≤ count m k := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (10:ℕ))
  filter_upwards [ht.eventually (eventually_gt_atTop (i^(m+1)))] with k hk
  have h : ¬ firstTerm m k ≤ i := by
    unfold firstTerm
    rw [threshold_le_iff]
    exact not_le_of_gt hk
  unfold count
  omega

private theorem sum_to_limit (m : ℕ)
    (hconv : Tendsto (fun k => (blockPrefix (fun n => (n:ℚ)^(m+1))
      (threshold 10 (m+1) (by omega)) 10 k : ℝ)) atTop (𝓝 (decimal m))) :
    HasSum (term m) (decimal m) := by
  let partialSum := fun n : ℕ => ∑ i ∈ range n, term m i
  have hp (i : ℕ) : 0 ≤ term m i := by unfold term; positivity
  have hmono : Monotone partialSum := by
    apply monotone_nat_of_le_succ
    intro n
    dsimp [partialSum]
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (hp n)
  have hs : Tendsto (fun k => partialSum (count m k)) atTop (𝓝 (decimal m)) :=
    hconv.congr (prefix_digits m)
  apply (hasSum_iff_tendsto_nat_of_nonneg hp _).mpr
  change Tendsto partialSum atTop (𝓝 (decimal m))
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨k,hk⟩ := (hs.eventually (lt_mem_nhds hx)).exists
    filter_upwards [eventually_ge_atTop (count m k)] with n hn
    exact lt_of_lt_of_le hk (hmono hn)
  · intro x hx
    apply Eventually.of_forall
    intro n
    obtain ⟨k,hk,hn⟩ := ((hs.eventually (gt_mem_nhds hx)).and (count_large m n)).exists
    exact lt_of_le_of_lt (hmono hn) hk

theorem concat_hasSum (m : ℕ) (_hm : m ≤ 1)
    (hconv : Tendsto (fun k => (Digital.Blocks.blockPrefix (fun n => (n:ℚ)^(m+1))
      (Digital.Blocks.threshold 10 (m+1) (by omega)) 10 k : ℝ)) atTop (𝓝 (decimal m))) :
    HasSum (fun i : ℕ => (((i+1:ℕ)^(m+1) : ℕ) : ℝ) /
      (10 : ℝ)^(∑ j ∈ Finset.range (i+1), (Nat.log 10 ((j+1)^(m+1)) + 1)))
      (decimal m) :=
  sum_to_limit m hconv

theorem concat_eq (m : ℕ) (hm : m ≤ 1)
    (hconv : Tendsto (fun k => (Digital.Blocks.blockPrefix (fun n => (n:ℚ)^(m+1))
      (Digital.Blocks.threshold 10 (m+1) (by omega)) 10 k : ℝ)) atTop (𝓝 (decimal m))) :
    concat m = decimal m :=
  (concat_hasSum m hm hconv).tsum_eq

end Seam
end
end SourceDigits


section SourceSeam
/-!
# Champernowne, Besicovitch and Liouville

The pair consists of the concatenations of positive integers and
positive squares, in base ten. The third coordinate can be ANY one
Liouville number. The final specialization starts at 1!, not at 0!.
-/

noncomputable section
open Finset
namespace Seam

/-- 0.123456789101112... -/
def champernowne : ℝ := concat 0
/-- 0.149162536496481100... -/
def besicovitch : ℝ := concat 1
/-- 0.110001000000... -/
def liouvilleConstant : ℝ := ∑' n : ℕ, 1 / (10:ℝ)^(n+1).factorial

theorem polynomial_measure :
    PolyBound champernowne besicovitch := by
  unfold champernowne besicovitch
  rw [concat_eq 0 (by decide) (conv 0 (by decide)), concat_eq 1 (by decide) (conv 1 (by decide))]
  exact to_bound _ _ leading_estimate

private theorem nonvanishing (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℤ) (t : ℕ × ℕ)
    (ht : t ∈ s) (_ : ∀ r ∈ s, Before r t) (hp : 0 < p t * (-1 : ℤ)^(degree t)) :
    (∑ r ∈ s, (p r:ℝ) * (champernowne^r.1 * besicovitch^r.2)) ≠ 0 := by
  obtain ⟨K, hK⟩ := polynomial_measure s
  let H := s.sup (fun r => (p r).natAbs)
  have hb : ∀ r ∈ s, (p r).natAbs ≤ 10^H :=
    fun _ hr => (show _ ≤ H from Finset.le_sup hr).trans (Nat.lt_pow_self (by decide)).le
  have hne : p t ≠ 0 := fun h => by simp [h] at hp
  exact abs_pos.mp (lt_of_lt_of_le (by positivity) (hK H p hb ⟨t,ht,hne⟩))

theorem champernowne_besicovitch :
    AlgebraicIndependent ℚ ![champernowne, besicovitch] :=
  to_indep _ _ nonvanishing

theorem pair_over_algebraic :
    AlgebraicIndependent (algebraicClosure ℚ ℝ) ![champernowne, besicovitch] :=
  to_indep_algebraic _ _ nonvanishing

theorem with_liouville (z : ℝ) (hz : Liouville z) :
    AlgebraicIndependent ℚ ![champernowne, besicovitch, z] :=
  to_triple _ _ _ (liouville_poly _ _ _ polynomial_measure hz)

theorem with_liouville_over_algebraic (z : ℝ) (hz : Liouville z) :
    AlgebraicIndependent (algebraicClosure ℚ ℝ) ![champernowne, besicovitch, z] :=
  to_triple_algebraic _ _ _ (liouville_poly _ _ _ polynomial_measure hz)

theorem classical_liouville : Liouville liouvilleConstant := by
  have hv : Liouville (liouvilleNumber 10) := by
    simpa using liouville_liouvilleNumber (m := 10) (by decide)
  have ht : liouvilleConstant = liouvilleNumber 10 - ((1/10:ℚ):ℝ) := by
    have he := (LiouvilleNumber.summable (m := 10) (by norm_num)).tsum_eq_zero_add
    unfold liouvilleNumber liouvilleConstant
    rw [he]
    norm_num
  rw [ht, ← forall_liouvilleWith_iff]
  exact fun p => (hv.liouvilleWith p).sub_rat _

theorem champernowne_besicovitch_liouville :
    AlgebraicIndependent ℚ ![champernowne, besicovitch, liouvilleConstant] :=
  with_liouville _ classical_liouville

end Seam
#print axioms Seam.polynomial_measure
#print axioms Seam.champernowne_besicovitch
#print axioms Seam.pair_over_algebraic
#print axioms Seam.with_liouville
#print axioms Seam.with_liouville_over_algebraic
#print axioms Seam.classical_liouville
#print axioms Seam.champernowne_besicovitch_liouville
end
end SourceSeam
