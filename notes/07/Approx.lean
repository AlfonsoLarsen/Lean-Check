module
public import Mathlib
public import Core
public import Coeff
public import Limits

@[expose] public section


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
