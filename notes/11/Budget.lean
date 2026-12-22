module
public import Expansion
public import Den

@[expose] public section

/-! # A quadratic upper bound on the cost of clearing every word -/

open Filter Topology Finset
open Seam (scale)
noncomputable section
namespace PowerSeam

def cost (s c B d N : ℕ) : ℕ :=
  4*s*B^d + (c*N+1)*d + (c*N+1)*c*(c*N+1)*2*d + 1

theorem cost_ok (S : Finset ℕ) (s : Finset (ℕ → ℕ)) (c B N d : ℕ)
    (hd : ∀ e ∈ s, degree S e ≤ d) :
    4 * Fintype.card (Words S s c N) * (B^d * rowDen c N ^ d) <
        10 ^ cost s.card c B d N := by
  classical
  have logbound (x : ℕ) : x < 10^x :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  calc
    _ ≤ 4 * (s.card * (c*N+1)^d) * (B^d * rowDen c N ^ d) := by
      gcongr
      exact card_words _ _ _ _ _ hd
    _ = (4*s.card*B^d) * (c*N+1)^d * rowDen c N ^ d := by ring
    _ ≤ 10^(4*s.card*B^d) * (10^(c*N+1))^d * 10^((c*N+1)*c*(c*N+1)*2*d) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (logbound _).le
        (Nat.pow_le_pow_left (logbound _).le _)) (den_log _ _ _)
    _ < 10 ^ cost s.card c B d N := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem cost_small (s c B d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (cost s c B d N : ℝ) < ε * (scale N : ℝ) := by
  let K := cost s c B d 1
  have h : Tendsto (fun n : ℕ => (K:ℝ) * ((n:ℝ)^2 / 10^n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<10)).const_mul (K:ℝ)
  filter_upwards [h.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with n hn h1
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at hn
  have hb : cost s c B d n ≤ K * n^2 := by
    have h2 : 1 ≤ n^2 := by nlinarith
    have h3 : n ≤ n^2 := by nlinarith
    have ha : c*n+1 ≤ (c*1+1)*n := by rw [add_mul, mul_one, one_mul]; omega
    calc
      _ ≤ 4*s*B^d * n^2 + ((c*1+1)*n^2)*d +
            ((c*1+1)*n)*c*((c*1+1)*n)*2*d + 1*n^2 := by
        unfold cost
        exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.le_mul_of_pos_right _ h2)
          (Nat.mul_le_mul_right _ (ha.trans (Nat.mul_le_mul_left _ h3))))
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul (Nat.mul_le_mul_right _ ha) ha)))) (Nat.le_mul_of_pos_right _ h2)
      _ = _ := by unfold K cost; ring
  refine lt_of_le_of_lt (Nat.cast_le.mpr hb) ?_
  rw [Nat.cast_mul, Nat.cast_pow]
  apply hn.trans_le
  exact mul_le_mul_of_nonneg_left (by
    unfold scale
    push_cast
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast h1)) hε.le

end PowerSeam
end

#print axioms PowerSeam.cost_ok
#print axioms PowerSeam.cost_small
