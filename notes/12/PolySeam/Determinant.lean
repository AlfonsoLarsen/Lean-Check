module

public import PolySeam.Base

@[expose] public section

/-! # Consecutive cuts
Normalize the Leibniz formula by the exponential of the diagonal cost. The
strict rearrangement inequality leaves just the identity permutation. -/

noncomputable section
namespace PolySeam
open Filter Topology Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem strict_cost {w m : ι → ℝ} (hw : StrictMono w) (hm : StrictAnti m)
    (σ : Equiv.Perm ι) (hσ : σ ≠ 1) :
    ∑ i, w i * m i < ∑ i, w (σ i) * m i := by
  apply (hw.monotone.antivary hm.antitone).sum_mul_lt_sum_comp_perm_mul_iff.mpr
  intro h
  have hmono : StrictMono σ := by
    intro i j hij
    have hle : w (σ i) ≤ w (σ j) := h (hm hij)
    exact lt_of_le_of_ne (hw.le_iff_le.mp hle) (σ.injective.ne hij.ne)
  apply hσ
  ext i
  exact congrFun hmono.eq_id i

private theorem exp_vanish {g scale : ℕ → ℝ} {c : ℝ}
    (hs : Tendsto scale atTop atTop)
    (hg : Tendsto (fun n => g n / scale n) atTop (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun n => Real.exp (-g n)) atTop (𝓝 0) := by
  have hg' : Tendsto g atTop atTop := by
    refine (hg.pos_mul_atTop hc hs).congr' ?_
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hg')

/-- A common row offset disappears from the cost difference by reindexing. -/
theorem assignment_gap (E : ℕ → ι → ι → ℝ) (L : ℕ → ι → ℝ)
    (scale : ℕ → ℝ) {w m : ι → ℝ}
    (hw : StrictMono w) (hm : StrictAnti m)
    (hs : Tendsto scale atTop atTop)
    (hE : ∀ i j, Tendsto (fun n => (E n i j - L n i) / scale n) atTop (𝓝 (w i * m j)))
    (σ : Equiv.Perm ι) (hσ : σ ≠ 1) :
    Tendsto (fun n => Real.exp ((∑ i, E n i i) - ∑ i, E n (σ i) i)) atTop (𝓝 0) := by
  have h1 := tendsto_finsetSum (s := univ) (fun i _ => hE (σ i) i)
  have h2 := tendsto_finsetSum (s := univ) (fun i _ => hE i i)
  have hh := h1.sub h2
  simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib, Equiv.sum_comp,
    sub_mul, sub_sub_sub_cancel_right] at hh
  have hv := exp_vanish (g := fun n => (∑ i, E n (σ i) i) - ∑ i, E n i i)
    hs (by simpa only [div_eq_mul_inv, sub_mul] using hh)
    (sub_pos.mpr (strict_cost hw hm σ hσ))
  simpa only [neg_sub] using hv

/-- The prefactor is allowed to depend both on the cut and on the label. -/
theorem exponential_det_limit
    (E A : ℕ → ι → ι → ℝ) (L : ℕ → ι → ℝ) (scale : ℕ → ℝ)
    {w m : ι → ℝ} (hw : StrictMono w) (hm : StrictAnti m)
    (hs : Tendsto scale atTop atTop)
    (hE : ∀ i j, Tendsto (fun n => (E n i j - L n i) / scale n) atTop (𝓝 (w i * m j)))
    {a : ι → ι → ℝ} (ha : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (a i j))) :
    Tendsto (fun n => (Matrix.of (fun i j => A n i j * Real.exp (-E n i j))).det *
      Real.exp (∑ i, E n i i)) atTop (𝓝 (∏ i, a i i)) := by
  classical
  let f (σ : Equiv.Perm ι) (n : ℕ) :=
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i, A n (σ i) i) *
    Real.exp ((∑ i, E n i i) - ∑ i, E n (σ i) i)
  have ht (σ : Equiv.Perm ι) : Tendsto (f σ) atTop
      (𝓝 (if σ = 1 then ∏ i, a i i else 0)) := by
    have hprod := tendsto_finsetProd (s := univ) (fun i _ => ha (σ i) i)
    split
    · subst σ
      simpa [f] using hprod
    · rename_i hσ
      have hgap := assignment_gap E L scale hw hm hs hE σ hσ
      simpa only [f, mul_zero] using
        (hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)).mul hgap
  have hsum := tendsto_finsetSum (s := univ) (fun σ _ => ht σ)
  simp only [sum_ite_eq', mem_univ, ite_true] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [Matrix.det_apply', sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  simp only [f, Matrix.of_apply, prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib,
    sub_eq_add_neg, Real.exp_add]
  ring

/-- For E(n,j) = L(n) + m(j) b^n + o(b^n), the matrix of successive
cuts weighted by b^(-E(n,j)) is eventually invertible. -/
theorem consecutive_det {J : ℕ} {b : ℝ} (hb : 1 < b)
    (E : ℕ → Fin J → ℕ) (A : ℕ → Fin J → ℝ) (L : ℕ → ℝ)
    {m a : Fin J → ℝ} (hm : StrictAnti m)
    (hE : ∀ j, Tendsto (fun n => ((E n j : ℝ) - L n) / b^n) atTop (𝓝 (m j)))
    (ha : ∀ j, Tendsto (fun n => A n j) atTop (𝓝 (a j))) (hne : ∀ j, a j ≠ 0) :
    ∀ᶠ n in atTop, (Matrix.of (fun i j : Fin J =>
      A (n+i.val) j / b^(E (n+i.val) j))).det ≠ 0 := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  let expn (n : ℕ) (i j : Fin J) := Real.log b * E (n+i.val) j
  let offset (n : ℕ) (i : Fin J) := Real.log b * L (n+i.val)
  let w (i : Fin J) := Real.log b * b^i.val
  have hw : StrictMono w := fun _ _ h =>
    mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hb h) (Real.log_pos hb)
  have ht (i j : Fin J) : Tendsto (fun n => (expn n i j - offset n i) / b^n)
      atTop (𝓝 (w i * m j)) := by
    refine (((hE j).comp (tendsto_add_atTop_nat i.val)).const_mul (w i)).congr'
      (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, expn, offset, w, pow_add]
    field_simp
  have hs := exponential_det_limit expn (fun n i j => A (n+i.val) j) offset
    (fun n => b^n) hw hm (tendsto_pow_atTop_atTop_of_one_lt hb) ht
    (a := fun _ j => a j) (fun i j => (ha j).comp (tendsto_add_atTop_nat i.val))
  have hk := hs.eventually_ne (prod_ne_zero_iff.mpr (fun i _ => hne i))
  filter_upwards [hk] with n hn
  have hh (i j : Fin J) : Real.exp (-expn n i j) = (b^E (n+i.val) j)⁻¹ := by
    rw [Real.exp_neg]
    simp only [expn, ← Real.rpow_def_of_pos hb0, Real.rpow_natCast]
  simpa only [hh, div_eq_mul_inv] using left_ne_zero_of_mul hn

/-- The same block cannot cancel in every one of the J consecutive cuts.
The stage at which this holds is independent of the coefficients. -/
theorem consecutive_cuts {J : ℕ} {b : ℝ} (hb : 1 < b)
    (E : ℕ → Fin J → ℕ) (A : ℕ → Fin J → ℝ) (L : ℕ → ℝ)
    {m a : Fin J → ℝ} (hm : StrictAnti m)
    (hE : ∀ j, Tendsto (fun n => ((E n j : ℝ) - L n) / b^n) atTop (𝓝 (m j)))
    (ha : ∀ j, Tendsto (fun n => A n j) atTop (𝓝 (a j))) (hne : ∀ j, a j ≠ 0) :
    ∀ᶠ n in atTop, ∀ z : Fin J → ℝ, z ≠ 0 → ∃ i : Fin J,
      ∑ j, z j * (A (n+i.val) j / b^(E (n+i.val) j)) ≠ 0 := by
  filter_upwards [consecutive_det hb E A L hm hE ha hne] with n hn
  intro z hz
  by_contra! hall
  apply hz
  have hli := Matrix.linearIndependent_cols_of_det_ne_zero hn
  refine funext (Fintype.linearIndependent_iff.mp hli z ?_)
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Matrix.of_apply,
    smul_eq_mul, Pi.zero_apply]
  exact hall i

end PolySeam
end
