module

public import Seam.Main

/-! Two closed controls. The first has genuinely nonintegral limiting
ratio but a whole colliding class vanishes. The second has integer ratio.
Both convergence statements are unconditional, not merely formal limits. -/

@[expose] public section
open Filter Topology
namespace SeamStar

def closedIndex : ℕ → ℕ
  | 0 => 2
  | k+1 => 3 * closedIndex k / 2

theorem closedIndex_two (k : ℕ) : 2 ≤ closedIndex k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [closedIndex]; omega

theorem closedIndex_strict : StrictMono closedIndex := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h := closedIndex_two k
  rw [closedIndex]
  omega

theorem closedIndex_ratio :
    Tendsto (fun k => (closedIndex (k+1) : ℝ) / closedIndex k) atTop (𝓝 (3/2 : ℝ)) := by
  have ht : Tendsto (fun k => (closedIndex k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp closedIndex_strict.tendsto_atTop
  have hz : Tendsto (fun k => (1 : ℝ) / closedIndex k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hlow : Tendsto (fun k => (3/2 : ℝ) - 1 / closedIndex k) atTop (𝓝 (3/2 : ℝ)) :=
    by simpa only [sub_zero] using (tendsto_const_nhds (x := (3/2:ℝ))).sub hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
  · intro k
    have hp : 0 < (closedIndex k : ℝ) :=
      Nat.cast_pos.mpr (by have := closedIndex_two k; omega)
    have h : 3 * closedIndex k ≤ 2 * closedIndex (k+1) + 1 := by rw [closedIndex]; omega
    have h' : 3 * (closedIndex k : ℝ) ≤ 2 * closedIndex (k+1) + 1 := by exact_mod_cast h
    dsimp only
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith
  · intro k
    have hp : 0 < (closedIndex k : ℝ) :=
      Nat.cast_pos.mpr (by have := closedIndex_two k; omega)
    have h : 2 * closedIndex (k+1) ≤ 3 * closedIndex k := by rw [closedIndex]; omega
    have h' : 2 * (closedIndex (k+1) : ℝ) ≤ 3 * closedIndex k := by exact_mod_cast h
    dsimp only
    rw [div_le_iff₀ hp]
    linarith

noncomputable def closedX (k : ℕ) : ℝ := (1/2 : ℝ) ^ closedIndex k

theorem closedMask_step (k : ℕ) :
    (1 + ((closedIndex k % 2 : ℕ) : ℝ)) * closedX k ^ 3 = closedX (k+1) ^ 2 := by
  unfold closedX
  rw [← pow_mul, ← pow_mul]
  rcases Nat.mod_two_eq_zero_or_one (closedIndex k) with h|h
  · have he : closedIndex k * 3 = closedIndex (k+1) * 2 := by rw [closedIndex]; omega
    rw [he,h]
    norm_num
  · have he : closedIndex k * 3 = closedIndex (k+1) * 2 + 1 := by rw [closedIndex]; omega
    rw [he,h,pow_succ]
    push_cast
    ring

theorem closedMask_hasSum :
    HasSum (fun k => closedX k ^ 2 - (1 + ((closedIndex k % 2 : ℕ) : ℝ)) * closedX k ^ 3)
      (1/16 : ℝ) := by
  simp_rw [closedMask_step]
  have hnon (k : ℕ) : 0 ≤ closedX k ^ 2 - closedX (k+1) ^ 2 := by
    unfold closedX
    rw [sub_nonneg, ← pow_mul, ← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.mul_le_mul_right 2 (closedIndex_strict.monotone (Nat.le_succ k)))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnon]
  have hz : Tendsto closedX atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (x := (1/2 : ℝ)) (by norm_num)).comp closedIndex_strict.tendsto_atTop
  have he (k) : (∑ i ∈ Finset.range k, (closedX i ^ 2 - closedX (i+1) ^ 2)) =
      1/16 - closedX k ^ 2 := by
    rw [Finset.sum_range_sub' (fun i => closedX i ^ 2)]
    norm_num [closedX,closedIndex]
  simp_rw [he]
  simpa using (tendsto_const_nhds (x := (1/16:ℝ))).sub (hz.pow 2)

theorem closedMask_value :
    (∑' k, (closedX k ^ 2 - (1 + ((closedIndex k % 2 : ℕ) : ℝ)) * closedX k ^ 3))
      = (1/16 : ℝ) := closedMask_hasSum.tsum_eq

theorem dyadic_finite (x : ℝ) (n : ℕ) :
    (1-x) * ∏ k ∈ Finset.range n, (1 + x ^ (2^k : ℕ)) = 1 - x ^ (2^n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ, pow_mul]
    ring


private theorem dyadic_mono (x : ℝ) (hx : |x| < 1)
    {s t : Finset ℕ} (hs : 0 ∈ s) (hst : s ⊆ t) :
    (∏ k ∈ s, (1+x^(2^k : ℕ))) ≤ ∏ k ∈ t, (1+x^(2^k : ℕ)) := by
  have h1 (k : ℕ) (hk : k ≠ 0) : 1 ≤ 1+x^(2^k : ℕ) := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [pow_succ,pow_mul]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h0 : 0 ≤ ∏ k ∈ s, (1+x^(2^k : ℕ)) := by
    apply Finset.prod_nonneg
    intro k _
    by_cases h : k = 0
    · subst k
      simp only [pow_zero,pow_one]
      linarith [(abs_lt.mp hx).1]
    · exact zero_le_one.trans (h1 k h)
  have hh : 1 ≤ ∏ k ∈ t \ s, (1+x^(2^k : ℕ)) := by
    apply Finset.one_le_prod₀
    intro k hk
    exact h1 k (fun he => (Finset.mem_sdiff.mp hk).2 (he.symm ▸ hs))
  exact (le_mul_of_one_le_left h0 hh).trans (Finset.prod_sdiff hst).le

/-- The finite telescope also yields the unordered infinite product.
Every factor after the first is at least one even if x is negative. -/
theorem dyadic_hasProd (x : ℝ) (hx : |x| < 1) :
    HasProd (fun k => 1+x^(2^k : ℕ)) (1/(1-x)) := by
  have hx0 : 1-x ≠ 0 := (sub_pos.mpr (abs_lt.mp hx).2).ne'
  have hm : StrictMono (fun k : ℕ => (2:ℕ)^k) := pow_right_strictMono₀ (by decide)
  have hz : Tendsto (fun k : ℕ => x^(2^k : ℕ)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (x := x) (by rwa [Real.norm_eq_abs])).comp hm.tendsto_atTop
  have he (n : ℕ) :
      (∏ k ∈ Finset.range n, (1+x^(2^k : ℕ))) = (1-x^(2^n : ℕ))/(1-x) := by
    rw [eq_div_iff hx0,mul_comm]
    exact dyadic_finite x n
  have ht : Tendsto (fun n => ∏ k ∈ Finset.range n, (1+x^(2^k : ℕ)))
      atTop (𝓝 (1/(1-x))) := by
    simp_rw [he]
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (1:ℝ))).sub hz).div_const (1-x)
  change Tendsto (fun s : Finset ℕ => ∏ k ∈ s, (1+x^(2^k : ℕ))) atTop _
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨n,hn,hny⟩ := ((eventually_gt_atTop 0).and (ht.eventually (lt_mem_nhds hy))).exists
    exact (eventually_ge_atTop (Finset.range n)).mono fun s hs =>
      hny.trans_le (dyadic_mono x hx (Finset.mem_range.mpr hn) hs)
  · intro y hy
    refine (eventually_ge_atTop ({0} : Finset ℕ)).mono fun s hs => ?_
    have h0 : 0 ∈ s := hs (Finset.mem_singleton_self 0)
    obtain ⟨n,hn⟩ := Finset.exists_nat_subset_range s
    obtain ⟨m,hm',hmy⟩ := ((eventually_ge_atTop n).and (ht.eventually (gt_mem_nhds hy))).exists
    exact (dyadic_mono x hx h0 (Finset.Subset.trans hn (Finset.range_mono hm'))).trans_lt hmy

theorem dyadic_product (x : ℝ) (hx : |x| < 1) :
    (∏' k, (1+x^(2^k : ℕ))) = 1/(1-x) := (dyadic_hasProd x hx).tprod_eq

end SeamStar
