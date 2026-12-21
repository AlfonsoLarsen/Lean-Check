module

public import Star.ProductGoal
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! A norm estimate for complex infinite products. No complex logarithm
or choice of a branch is involved. -/

@[expose] public section
open Filter Topology Height
namespace Star

theorem product_geometric_tail {u : ℕ → ℕ} (hu : StrictMono u)
    {t B : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (hB : 0 ≤ B)
    (z : ℕ → ℂ) (hz : ∀ k, ‖z k‖ ≤ B * t ^ u k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k,
      HasProd (fun i => 1 + z (i + k)) (∏' i, (1 + z (i + k))) ∧
      ‖(∏' i, (1 + z (i + k))) - 1‖ ≤ C * t ^ u k := by
  have hg := summable_geometric_of_lt_one ht ht1
  let A := B * (1 - t)⁻¹
  have hA : 0 ≤ A := mul_nonneg hB (inv_nonneg.mpr (sub_nonneg.mpr ht1.le))
  refine ⟨A * Real.exp A, mul_nonneg hA (Real.exp_pos _).le, fun k => ?_⟩
  have shift (i : ℕ) : u k + i ≤ u (i + k) := by
    induction i with
    | zero => simp
    | succ i ih => exact lt_of_le_of_lt ih (hu (show i + k < i.succ + k by omega))
  have hcomp (i : ℕ) : ‖z (i+k)‖ ≤ B * t ^ u k * t ^ i := by
    rw [mul_assoc, ← pow_add]
    exact (hz _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht ht1.le (shift i)) hB)
  have hs : Summable (fun i => ‖z (i+k)‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) hcomp (hg.mul_left (B * t ^ u k))
  have hp := (multipliable_one_add_of_summable (f := fun i => z (i+k)) hs).hasProd
  refine ⟨hp, le_of_tendsto' (hp.tendsto_prod_nat.sub_const 1).norm fun n => ?_⟩
  let s := ∑ i ∈ Finset.range n, ‖z (i+k)‖
  have hmajor : s ≤ A * t ^ u k := by
    have hsum := hs.tsum_le_tsum hcomp (hg.mul_left (B * t ^ u k))
    rw [tsum_mul_left, tsum_geometric_of_lt_one ht ht1, mul_right_comm] at hsum
    exact (hs.sum_le_tsum _ (fun i _ => norm_nonneg _)).trans hsum
  have hsmall := hmajor.trans (mul_le_of_le_one_right hA (pow_le_one₀ ht ht1.le))
  have hlin : Real.exp s - 1 ≤ s * Real.exp s := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-s)) (Real.exp_pos s).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  refine ((Finset.range n).norm_prod_one_add_sub_one_le (fun i => z (i+k))).trans
    (hlin.trans ?_)
  rw [mul_right_comm A]
  exact mul_le_mul hmajor (Real.exp_le_exp.mpr hsmall) (Real.exp_pos _).le (by positivity)

theorem product_gap {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    {r : ℝ} (hr : 1 < r) (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r)) :
    Tendsto (fun k => u (k+1) - u k) atTop atTop := by
  have hm : Tendsto (fun k => (u k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop
  have ht := (hl.sub_const (1:ℝ)).pos_mul_atTop (sub_pos.mpr hr) hm
  refine (tendsto_natCast_atTop_iff (R := ℝ)).mp (ht.congr ?_)
  intro k
  rw [Nat.cast_sub (hu.monotone (Nat.le_succ _)), sub_mul, div_mul_cancel₀ _ (by
    exact_mod_cast (hp k).ne'), one_mul]

theorem product_scaled_error {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    {r : ℝ} (hr : 1 < r) (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r))
    {α : ℂ} (ha : α ≠ 0) (ha1 : ‖α‖ < 1)
    (z : ℕ → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ k, ‖z k‖ ≤ B * ‖α‖ ^ u k)
    (Y : ℕ → ℂ) (hrec : ∀ k, Y k = z k + (1 + z k) * Y (k+1))
    {C : ℝ} (hY : ∀ k, ‖Y k‖ ≤ C * ‖α‖ ^ u k) :
    Tendsto (fun k => (Y k - z k) / α ^ u k) atTop (𝓝 0) := by
  have hgap := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ha1).comp
    (product_gap hu hp hr hl)
  have hzero : Tendsto (fun k => (1 + z k) * Y (k+1) / α ^ u k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := hgap.const_mul ((1+B)*C)
    rw [mul_zero] at h
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h
    have hz' := (hbound k).trans (mul_le_of_le_one_right hB
      (pow_le_one₀ (norm_nonneg _) ha1.le))
    have hle : ‖1 + z k‖ ≤ 1+B := by
      simpa using (norm_add_le 1 (z k)).trans (add_le_add le_rfl hz')
    dsimp only [Function.comp_apply]
    rw [norm_div, norm_mul, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr ha) _),
      mul_assoc _ (‖α‖ ^ _), ← pow_add, Nat.sub_add_cancel (hu.monotone (Nat.le_succ _)),
      mul_assoc]
    exact mul_le_mul hle (hY _) (norm_nonneg _) (by positivity)
  refine hzero.congr (fun k => ?_)
  rw [hrec k, add_sub_cancel_left]

end Star
