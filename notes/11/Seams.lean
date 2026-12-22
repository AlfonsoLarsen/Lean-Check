module
public import Potential
public import Series

@[expose] public section

/-! # The infinite seam identity and the error at every boundary

Use the prefix and its rational continuation as a lower and upper
approximation. The former increases and the latter decreases, even when
two or more consecutive boundaries have the same decimal position.
-/
open Finset Filter Topology Digital.Blocks
noncomputable section
namespace PowerSeam

def start (m : ℕ) := threshold 10 (m+1) (by omega)
def blocks (m k : ℕ) : ℝ :=
  (blockPrefix (fun n => (n:ℚ)^(m+1)) (start m) 10 k : ℝ)
def seamCut (m : ℕ) (u : ℕ → ℚ) (k : ℕ) : ℝ :=
  (u 0 : ℝ) + ∑ j ∈ range k, (u (j+1) : ℝ) / (10:ℝ)^Seam.len m (j+1)
def denom (m k : ℕ) : ℚ := ((10:ℚ)^(k+1)-1)^(m+2)

private theorem start_bound (m k : ℕ) :
    start m k ^ (m+1) ≤ 2^(m+1) * 10^k := by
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
    _ = _ := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hlt.le

private theorem blocks_mono (m : ℕ) : Monotone (blocks m) := by
  apply monotone_nat_of_le_succ
  intro k
  unfold blocks blockPrefix
  rw [sum_range_succ, Rat.cast_add]
  apply le_add_of_nonneg_right
  apply Rat.cast_nonneg.mpr
  apply div_nonneg _ (by positivity)
  exact sum_nonneg (fun _ _ => by positivity)

/-- The complete set of local properties used for polynomial evaluation. -/
structure Data (m : ℕ) where
  u : ℕ → ℚ
  bound : ℚ
  positive : 0 < bound
  initial : 0 < u 0
  negative : ∀ k, u (k+1) < 0
  bounded : ∀ k, |u k| ≤ bound
  firstDen : ∃ z : ℤ, u 0 * denom m 0 = (z:ℚ)
  nextDen : ∀ k, ∃ z : ℤ, u (k+1) * (denom m k * denom m (k+1)) = (z:ℚ)
  error : ∀ k, 0 ≤ seamCut m u k - blocks m k ∧
    seamCut m u k - blocks m k ≤ (bound:ℝ) / (10:ℝ)^Seam.len m k

theorem data_exists (m : ℕ) : Nonempty (Data m) := by
  obtain ⟨A, step, pos, decr, den, C, hC, major⟩ := power_potential (m+1)
  let F := fun j => A ((10:ℚ)^(j+1))
  let M := 2 * C * (2:ℚ)^(m+1)
  have mp : 0 < M := by unfold M; positivity
  have rb (j : ℕ) : 1 < (10:ℕ)^(j+1) := one_lt_pow₀ (by decide) (by omega)
  have rq (j : ℕ) : 1 < (10:ℚ)^(j+1) := one_lt_pow₀ (by norm_num) (by omega)
  have sp (k : ℕ) : 0 < start m k := threshold_pos _ _ (by decide) (by omega) _
  have fp (j k : ℕ) : 0 < F j (start m k) := pos _ (rq j) _ (sp k)
  have fd (j n : ℕ) : ∃ z : ℤ, F j n * denom m j = (z:ℚ) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, F, denom] using den _ n (rb j)
  have fb (j k : ℕ) (hk : k ≤ j+1) : F j (start m k) ≤ M := by
    have hu : F j (start m k) ≤ C * (start m k:ℚ)^(m+1) / ((10:ℚ)^(j+1)-1) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat, F] using major _ _ (rb j) (sp k)
    have hn : (start m k : ℚ)^(m+1) ≤ (2:ℚ)^(m+1) * 10^(j+1) := by
      exact_mod_cast (start_bound m k).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk))
    have h2 : (2:ℚ) ≤ 10^(j+1) := by
      exact_mod_cast (show 2 ≤ (10:ℕ)^(j+1) from rb j)
    refine hu.trans ((div_le_iff₀ (sub_pos.mpr (rq j))).mpr ?_)
    calc
      _ ≤ C * (2^(m+1) * 10^(j+1)) := mul_le_mul_of_nonneg_left hn hC.le
      _ = C * 2^(m+1) * 10^(j+1) := by ring
      _ ≤ C * 2^(m+1) * (2 * (10^(j+1)-1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by unfold M; ring
  let u : ℕ → ℚ := fun
    | 0 => F 0 (start m 0)
    | j+1 => F (j+1) (start m (j+1)) - F j (start m (j+1))
  have neg (k : ℕ) : u (k+1) < 0 :=
    sub_neg.mpr (decr _ _ (rq k) (pow_right_strictMono₀ (by norm_num : (1:ℚ)<10)
      (Nat.lt_succ_self (k+1))) _ (sp (k+1)))
  refine ⟨⟨u, M, mp, fp 0 0, neg, ?_, fd 0 _, ?_, ?_⟩⟩
  · intro k
    cases k with
    | zero => exact (abs_of_pos (fp 0 0)).le.trans (fb 0 0 (by omega))
    | succ k =>
      rw [abs_of_neg (neg k)]
      change -(F (k+1) (start m (k+1)) - F k (start m (k+1))) ≤ M
      linarith [fp (k+1) (k+1), fb k (k+1) le_rfl]
  · intro k
    obtain ⟨z, hz⟩ := fd (k+1) (start m (k+1))
    obtain ⟨w, hw⟩ := fd k (start m (k+1))
    let d := fun i : ℕ => ((10:ℤ)^(i+1)-1)^(m+2)
    have hd (i : ℕ) : (d i : ℚ) = denom m i := by norm_num [d, denom]
    refine ⟨z * d k - w * d (k+1), ?_⟩
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, hd, hd, ← hz, ← hw]
    dsimp only [u]
    ring
  · intro k
    have he := prefix_eq (fun n => (n:ℚ)^(m+1)) (start m) 10 k
      (threshold_mono 10 (m+1) (by decide) (by omega)) (by norm_num) F
      (fun j => step _ (rq j))
    have hdiff : seamCut m u k - blocks m k =
        (F k (start m k) : ℝ) / (10:ℝ)^Seam.len m k := by
      unfold blocks
      rw [he]
      have hl (i : ℕ) : width (start m) i = Seam.len m i := rfl
      simp only [seamCut, u, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_pow,
        Rat.cast_sum, Rat.cast_ofNat, hl, sub_sub_cancel]
    rw [hdiff]
    exact ⟨div_nonneg (by exact_mod_cast (fp k k).le) (by positivity),
      div_le_div_of_nonneg_right (by exact_mod_cast fb k k (by omega)) (by positivity)⟩

variable {m : ℕ}

theorem Data.antitone (p : Data m) : Antitone (seamCut m p.u) := by
  apply antitone_nat_of_succ_le
  intro k
  unfold seamCut
  rw [sum_range_succ, ← add_assoc]
  exact add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (p.negative k).le) (by positivity))

/-- Certified error for the real decimal, including cuts with empty blocks. -/
theorem Data.truncation (p : Data m) (k : ℕ) :
    0 ≤ seamCut m p.u k - Seam.concat m ∧
    seamCut m p.u k - Seam.concat m ≤ (p.bound:ℝ) / (10:ℝ)^Seam.len m k := by
  have hp : Tendsto (blocks m) atTop (𝓝 (Seam.concat m)) := prefix_limit m
  have hlow : blocks m k ≤ Seam.concat m := by
    apply ge_of_tendsto hp
    filter_upwards [eventually_ge_atTop k] with n hn
    exact blocks_mono m hn
  have hhigh : Seam.concat m ≤ seamCut m p.u k := by
    apply le_of_tendsto hp
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (sub_nonneg.mp (p.error n).1).trans (p.antitone hn)
  exact ⟨sub_nonneg.mpr hhigh, (sub_le_sub_left hlow _).trans (p.error k).2⟩

theorem Data.cut_limit (p : Data m) :
    Tendsto (seamCut m p.u) atTop (𝓝 (Seam.concat m)) := by
  have hz : Tendsto (fun k => (p.bound:ℝ) / (10:ℝ)^Seam.len m k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 10)).comp (len_tendsto m))
  have hup := hz.const_add (Seam.concat m)
  rw [add_zero] at hup
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun k => sub_nonneg.mp (p.truncation k).1)
    (fun k => by linarith [(p.truncation k).2])

/-- Absolute summability and the exact infinite correction to the initial continuation. -/
theorem Data.seam_identity (p : Data m) :
    HasSum (fun j : ℕ => (p.u (j+1) : ℝ) / (10:ℝ)^Seam.len m (j+1))
      (Seam.concat m - (p.u 0 : ℝ)) := by
  let f := fun j : ℕ => (p.u (j+1) : ℝ) / (10:ℝ)^Seam.len m (j+1)
  have hp (j : ℕ) : 0 ≤ -(f j) := neg_nonneg.mpr
    (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (p.negative j).le) (by positivity))
  have hs : HasSum (fun j => -(f j)) ((p.u 0:ℝ) - Seam.concat m) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg hp _).mpr
    have h := p.cut_limit.const_sub (p.u 0:ℝ)
    refine h.congr (fun k => ?_)
    dsimp only [seamCut, f]
    rw [sum_neg_distrib]
    ring
  simpa only [neg_neg, neg_sub, f] using hs.neg

end PowerSeam
end

#print axioms PowerSeam.data_exists
#print axioms PowerSeam.Data.truncation
#print axioms PowerSeam.Data.seam_identity
