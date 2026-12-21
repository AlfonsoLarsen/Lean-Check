module
public import AI.ManyBasis
public import AI.ManyField
import all AI.Back
public import AI.Small
public import Mathlib

/-! The loss coming from a fixed positive valuation can be amplified uniformly
for every refinement q.  All new scales are algebraic over the original one. -/

@[expose] public section
namespace Fred
open Seam SeamAI Filter Topology Kepler.Moving Height
noncomputable section
variable {E : Subfield ℂ} {U : Ultrafilter ℕ} {u : ℕ → ℕ} {α : E}

theorem amplify (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    {y : H U E} (hy : ¬ (y ≠ 0 ∧ y⁻¹ ∈ S g E)) (W : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ q : ℕ, 0 < q →
      Scaled (S g E) (scale U α u (L*q)) (W*q) y := by
  obtain ⟨f,rfl⟩ := rep y
  obtain ⟨ε,he,hb⟩ := SeamAI.margin g f hy
  let c := -Real.log ‖(α:ℂ)‖
  have hc : 0 < c := neg_pos.mpr (Real.log_neg (norm_pos_alpha ha) ha1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((W:ℝ) * c / ε))] with L hL
  intro q hq
  let x (k : ℕ) := α ^ (u k / (L*q))
  let v (k : ℕ) := f k / x k ^ (W*q)
  refine ⟨Seam.mk U v, (mem_S _).mpr (slow_const g 1 ?_), ?_⟩
  · filter_upwards [hb] with k hk
    simp only [v, x, Subfield.coe_div,val_pow,norm_div,norm_pow]
    apply div_le_one_of_le₀ _ (by positivity)
    apply hk.trans
    conv_rhs => rw [← Real.exp_log (norm_pos_alpha ha), ← Real.exp_natCast_mul,
      ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hh : (W:ℝ)*c < ↑L*ε := (div_lt_iff₀ he).mp hL
    have hdiv : (↑(u k / (L*q)):ℝ) * (L * (q:ℝ)) ≤ u k := by
      exact_mod_cast Nat.div_mul_le_self (u k) (L*q)
    have H₁ := mul_le_mul_of_nonneg_right hh.le
      (show (0:ℝ) ≤ ↑(u k / (L*q)) * (q:ℝ) by positivity)
    have H₂ := mul_le_mul_of_nonneg_right hdiv he.le
    push_cast
    unfold c at H₁
    linarith only [H₁,H₂]
  · rw [scale, ← map_pow, ← map_mul]
    apply congrArg (Seam.mk _)
    funext k
    exact (mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ ha))).symm

variable [NumberField E]

theorem root_integral (g : Frame U u) (ha : α ≠ 0)
    {B : Subfield (H U E)} (hB : subK g E ≤ B) (m : ℕ) (hm : 0 < m) :
    IsIntegral (Subfield.closure ((B : Set (H U E)) ∪ {scale U α u 1}))
      (scale U α u m) := by
  let K := Subfield.closure ((B : Set (H U E)) ∪ {scale U α u 1})
  let y := Seam.mk U (fun k => α^(u k % m))
  have hy : y ∈ subK g E := by
    apply (mem_R g).mpr
    intro ε he
    filter_upwards [const_bound g (m * logHeight₁ α) he] with k hk
    rw [logHeight₁_pow]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt _ hm).le)
      (zero_le_logHeight₁ α)).trans hk
  have hy0 : y ≠ 0 := by
    intro h
    obtain ⟨k,hk⟩ := (mk_eq.mp (show y = Seam.mk U (fun _ => (0:E)) from h)).exists
    exact pow_ne_zero _ ha hk
  have hprod : scale U α u 1 = (scale U α u m)^m * y := by
    unfold scale y
    rw [← map_pow, ← map_mul]
    apply congrArg (Seam.mk U)
    funext k
    simp only [Pi.mul_apply, Pi.pow_apply, ← pow_mul, ← pow_add, Nat.div_one,
      Nat.mul_comm _ m, Nat.add_comm _ (u k % m), Nat.mod_add_div]
  have hmem : (scale U α u m)^m ∈ K := by
    rw [(eq_div_iff hy0).mpr hprod.symm]
    exact K.div_mem (Subfield.subset_closure (Or.inr rfl))
      (Subfield.subset_closure (Or.inl (hB hy)))
  apply IsIntegral.of_pow hm
  exact isIntegral_algebraMap (x := (⟨_,hmem⟩ : K))

end
end Fred
