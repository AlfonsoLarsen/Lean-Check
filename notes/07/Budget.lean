module
public import Core

@[expose] public section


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
