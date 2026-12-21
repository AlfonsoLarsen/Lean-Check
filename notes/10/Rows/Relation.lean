module
public import Rows.Mono
public import AI.Dependent
public import AI.Newton

/-!
A polynomial vanishing on the limiting rows gives a fixed nonzero vector of
coefficients on its support. An eventual relation to all orders can then be
read at a specified cut, with the precision given by the tail at that cut.
-/
@[expose] public section
namespace RowAI
open Seam SeamAI Kepler.Moving Filter Topology MvPolynomial
noncomputable section

variable {ι : Type} [Fintype ι]

private lemma eval_on_support {K : Type} [Field K] [CharZero K]
    (B : Subfield K) (z : ι → K) (F : MvPolynomial ι ℚ) :
    aeval z F = ∑ p : ↥(F.support), ((F.coeff p.val : B) : K) * ∏ i, z i ^ p.val i := by
  let f : (ι →₀ ℕ) → K := fun m => ((F.coeff m : B) : K) * ∏ i, z i ^ m i
  calc
    _ = aeval z (∑ m ∈ F.support, monomial m (F.coeff m)) := congrArg _ (as_sum F)
    _ = ∑ m ∈ F.support, f m := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro m _
      have he : ((F.coeff m : B) : K) = (F.coeff m : K) := map_ratCast B.subtype _
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      unfold f
      rw [he, eq_ratCast]
    _ = _ := (Finset.sum_attach F.support f).symm

variable {E : Subfield ℂ} [NumberField E] {α : E} {u : ℕ → ℕ} {U : Ultrafilter ℕ}

/-- The coefficient vector is independent of both the cut and the precision. -/
theorem row_relation (R : Ratio) (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hp : ∀ k, 2 ≤ u k)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((R.p:ℝ)/R.q)))
    (s : ι → ℕ) (hs : ∀ i, 0 < s i) (F : MvPolynomial ι ℚ) (hF0 : F ≠ 0)
    (hF : aeval (fun i => rowValue (α:ℂ) u (s i)) F = 0) :
    ∃ c : ↥(F.support) → subK g E, c ≠ 0 ∧ ∀ n : ℕ, ∀ᶠ j in atTop,
      Scaled (S g E) (scale U α u 1) n
        (∑ i : ↥(F.support), (c i : H U E) * rowMono U α u s i.val j) := by
  let := signs_charZero U E
  let c : ↥(F.support) → subK g E := fun i => (F.coeff i.val : subK g E)
  refine ⟨c, ?_, ?_⟩
  · obtain ⟨m,hm⟩ := support_nonempty.mpr hF0
    have hn : (F.coeff m : subK g E) ≠ 0 := Rat.cast_ne_zero.mpr (mem_support_iff.mp hm)
    exact fun he => hn (congrFun he ⟨m,hm⟩)
  intro n
  have ht := tendsto_pow_atTop_atTop_of_one_lt R.gt
  filter_upwards [ht.eventually (eventually_gt_atTop (n:ℝ))] with j hj
  have hw : (n:ℝ) / (↑(1:ℕ) : ℝ) < ((R.p:ℝ)/R.q)^j := by
    rw [Nat.cast_one, div_one]
    exact hj
  have h := row_scaled g ha ha1 hp hl s hs Nat.one_pos hw F hF
  rw [eval_on_support (subK g E)] at h
  exact h

/-- At an earlier cut the eventual relation still vanishes to every order
strictly below the frequency of that cut, on any refined grid. -/
theorem row_settled (R : Ratio) (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hp : ∀ k, 2 ≤ u k)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((R.p:ℝ)/R.q)))
    (s : ι → ℕ) (hs : ∀ i, 0 < s i) {σ : Type} [Fintype σ]
    (p : σ → ι →₀ ℕ) (c : σ → subK g E)
    (hrel : ∀ n : ℕ, ∀ᶠ j in atTop, Scaled (S g E) (scale U α u 1) n
      (∑ i, (c i : H U E) * rowMono U α u s (p i) j))
    {J d w : ℕ} (hd : 0 < d) (hw : (w:ℝ)/d < ((R.p:ℝ)/R.q)^J) :
    Scaled (S g E) (scale U α u d) w
      (∑ i, (c i : H U E) * rowMono U α u s (p i) J) := by
  obtain ⟨j,hj,h⟩ := ((eventually_ge_atTop J).and (hrel w)).exists
  have hsc := (back_scale g ha hd h).weaken (scale_S g ha1 d) (Nat.le_mul_of_pos_right w hd)
  have hBS : (subK g E).toSubring ≤ S g E := R_le_S g
  have hdiff : Scaled (S g E) (scale U α u d) w
      ((∑ i, (c i : H U E) * rowMono U α u s (p i) j) -
       (∑ i, (c i : H U E) * rowMono U α u s (p i) J)) := by
    rw [← Finset.sum_sub_distrib]
    apply index_scaled_sum
    intro i _
    rw [← mul_sub, mul_comm]
    exact scMul (rowMono_close R g ha ha1 hp hl s hs (p i) hj hd hw) (hBS (c i).property)
  have hfinal := scAdd hsc (scNeg hdiff)
  rwa [← sub_eq_add_neg, sub_sub_cancel] at hfinal

end
end RowAI
