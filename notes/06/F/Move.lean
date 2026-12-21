module
public import F.Limit
import all F.Limit

/-!
# Finite support, moving coefficients

A sequence of very small polynomial values of bounded degree induces a
nonzero polynomial over the small-height subfield. Its values on shifted
prefixes have arbitrarily high order. One extra unit of order absorbs the
size of the coefficients.
-/

@[expose] public section
open Height Filter Topology Seam Kepler.Moving MvPolynomial SeamAI

namespace Fred
noncomputable section

variable {ι : Type} [Fintype ι] {E : Subfield ℂ} [NumberField E] {α : E}
  {U : Ultrafilter ℕ} {u : ℕ → ℕ}

private theorem absorb (hu : ∀ k, 0 < u k) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    {a : ℕ → E} (has : Tendsto (fun k => logHeight₁ (a k) / (u k:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ‖(a k : ℂ)‖ * ‖(α:ℂ)‖^(u k) ≤ 1 := by
  have h := neg_pos.mpr (Real.log_neg (norm_pos_alpha ha) ha1)
  filter_upwards [has.eventually (gt_mem_nhds h)] with k hk
  have he := (div_lt_iff₀ (Nat.cast_pos.mpr (hu k))).mp hk
  apply (mul_le_mul_of_nonneg_right (norm_le_exp_height (a k))
    (pow_nonneg (norm_nonneg (α:ℂ)) (u k))).trans
  rw [← Real.exp_log (norm_pos_alpha ha), ← Real.exp_natCast_mul, ← Real.exp_add,
      Real.exp_le_one_iff]
  linarith only [he]

omit [NumberField E] in
private theorem monomial_error {z : ι → ℕ → ℂ} {v : ι → ℂ} {c : ℝ} {t : ℕ → ℝ}
    (ht : ∀ k, 0 ≤ t k) (ht' : ∀ k, t k ≤ 1)
    (hz : ∀ j, ∀ᶠ k in atTop, ‖z j k - v j‖ ≤ c * t k) (m : ι →₀ ℕ) :
    ∃ B : ℝ, ∀ᶠ k in atTop,
      ‖(∏ i, z i k ^ m i) - (∏ i, v i ^ m i)‖ ≤ B * t k := by
  obtain ⟨B,hB⟩ := aeval_bound_rat ht ht' hz (monomial m 1)
  refine ⟨B,?_⟩
  filter_upwards [hB] with k hk
  rw [aeval_monomial, aeval_monomial, map_one, one_mul, one_mul,
      Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)] at hk
  exact hk

private theorem move_bound (hu : ∀ k, 0 < u k) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    {z : ι → ℕ → E} {v : ι → ℂ} {C : ℝ} (N : ℕ)
    (hz : ∀ i, ∀ᶠ k in atTop,
      ‖(z i k : ℂ) - v i‖ ≤ C * ‖(α:ℂ)‖ ^ (u k * (N+1)))
    (s : Finset (ι →₀ ℕ)) (a : ℕ → (ι →₀ ℕ) → E)
    (has : ∀ m ∈ s, Tendsto (fun k => logHeight₁ (a k m) / (u k:ℝ)) atTop (𝓝 0))
    (hav : ∀ᶠ k in atTop,
      ‖∑ m ∈ s, (a k m : ℂ) * ∏ i, v i ^ (m i)‖ ≤ ‖(α:ℂ)‖ ^ (u k * N)) :
    ∃ D : ℝ, ∀ᶠ k in atTop, ‖((∑ m ∈ s, a k m * ∏ i, z i k ^ m i : E) : ℂ)‖ ≤
      D * ‖(α:ℂ)‖ ^ (u k * N) := by
  choose B hB using fun m => monomial_error
    (t := fun k => ‖(α:ℂ)‖^(u k*(N+1))) (fun _ => pow_nonneg (norm_nonneg _) _)
    (fun _ => pow_le_one₀ (norm_nonneg _) ha1.le) hz m
  refine ⟨(∑ m ∈ s, B m) + 1,?_⟩
  have ha' : ∀ᶠ k in atTop, ∀ m ∈ s, ‖(a k m : ℂ)‖ * ‖(α:ℂ)‖^(u k) ≤ 1 :=
    (s.eventually_all).mpr fun m hm => absorb hu ha ha1 (a := fun k => a k m) (has m hm)
  filter_upwards [ha',hav,(s.eventually_all).mpr (fun m _ => hB m)] with k hk hev he
  change ‖E.subtype (∑ m ∈ s, a k m * ∏ i, z i k ^ m i)‖ ≤ _
  simp only [map_sum,map_mul,map_prod,map_pow,Subfield.subtype_apply]
  rw [add_mul,one_mul]
  apply (norm_le_norm_sub_add _ _).trans
  refine add_le_add ?_ hev
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  rw [← mul_sub,norm_mul]
  apply (mul_le_mul_of_nonneg_left (he m hm) (norm_nonneg _)).trans
  have hp := (norm_nonneg _).trans (he m hm)
  have hn : 0 ≤ B m :=
    nonneg_of_mul_nonneg_left hp (pow_pos (norm_pos_alpha ha) _)
  have hb := mul_le_mul_of_nonneg_right (hk m hm)
    (mul_nonneg hn (pow_nonneg (norm_nonneg (α:ℂ)) (u k*N)))
  rw [one_mul] at hb
  rw [Nat.mul_succ,pow_add]
  exact le_trans (le_of_eq (by ring)) hb

/-- Serialize a finite family of varying coefficient vectors and then
evaluate each polynomial on the shifted prefixes. -/
theorem move (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    {d : ι → ℕ} {n : ι → ℕ → ℕ} {c : ι → ℕ → E} (hd : ∀ i, 2 ≤ d i)
    (hc : ∀ i, Tendsto (fun k => logHeight₁ (c i k) / (d i:ℝ)^k) atTop (𝓝 0))
    (_hn : ∀ i, Tendsto (n i) atTop atTop)
    (hs : ∀ i, Tendsto (fun k => (d i:ℝ)^(n i k)/(u k:ℝ)) atTop (𝓝 1))
    (s : Finset (ι →₀ ℕ)) (a : ℕ → (ι →₀ ℕ) → E)
    (han : ∀ k, ∃ m ∈ s, a k m ≠ 0)
    (has : ∀ m ∈ s, Tendsto (fun k => logHeight₁ (a k m) / (u k:ℝ)) atTop (𝓝 0))
    (hav : ∀ N : ℕ, ∀ᶠ k in atTop,
      ‖∑ m ∈ s, (a k m : ℂ) * ∏ i, (value α (d i) (c i))^(m i)‖ ≤ ‖(α:ℂ)‖ ^ (u k * N)) :
    ∃ P : MvPolynomial ι (subK g E), P ≠ 0 ∧ ∀ N : ℕ, ∀ᶠ j in atTop,
      Scaled (S g E) (scale U α u 1) N
        (MvPolynomial.aeval (fun i => Z U α (d i) (c i) (fun k => n i k + j)) P) := by
  classical
  have ht (m) (hm : m ∈ s) : Seam.mk U (fun k => a k m) ∈ subK g E := by
    apply (mem_R g).mpr
    intro ε hε
    filter_upwards [((has m hm).eventually (gt_mem_nhds hε)).filter_mono g.up] with k hk
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr (g.pos k))).mp hk).le
  let b := fun (m : ι →₀ ℕ) =>
    if hm : m ∈ s then (⟨Seam.mk U (fun k => a k m),ht m hm⟩ : subK g E) else 0
  have hbm (m) (hm : m ∈ s) :
      algebraMap (subK g E) (H U E) (b m) = Seam.mk U (fun k => a k m) := by
    unfold b
    rw [dite_eq_left hm]
    rfl
  let P : MvPolynomial ι (subK g E) := ∑ m ∈ s, monomial m (b m)
  have hP : P ≠ 0 := by
    intro he
    have hzero : ∀ᶠ k in (U : Filter ℕ), ∀ m ∈ s, a k m = 0 := by
      apply (s.eventually_all).mpr
      intro m hm
      have h : P.coeff m = b m := by
        simp only [P, coeff_sum, coeff_monomial, Finset.sum_ite_eq, ite_eq_left hm]
      have hb : b m = 0 := by rw [← h,he]; rfl
      have heq : Seam.mk U (fun k => a k m) = Seam.mk U (fun _ => (0:E)) := by
        rw [← hbm m hm,hb,map_zero]
        rfl
      exact mk_eq.mp heq
    obtain ⟨k,hk⟩ := hzero.exists
    obtain ⟨m,hm,hne⟩ := han k
    exact hne (hk m hm)
  refine ⟨P,hP,?_⟩
  intro N
  choose C hC hbound using fun i => pref_tail ha ha1 (hd i) (hc i)
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  filter_upwards [eventually_ge_atTop (4*(N+1))] with j hj
  let z := fun i k => pref α (d i) (c i) (n i k + j)
  let v := fun i => value α (d i) (c i)
  have hz (i) : ∀ᶠ k in atTop,
      ‖(z i k : ℂ) - v i‖ ≤ B * ‖(α:ℂ)‖ ^ (u k * (N+1)) := by
    filter_upwards [shift_order g.pos (hd i) (hs i) hj] with k hk
    rw [Nat.div_one] at hk
    apply (hbound i (n i k+j)).trans
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) ha1.le hk)
      (hC i).le).trans (mul_le_mul_of_nonneg_right (hB (Set.mem_range_self i))
        (pow_nonneg (norm_nonneg _) _))
  obtain ⟨D,hD⟩ := move_bound g.pos ha ha1 N hz s a has (hav N)
  let f := fun k => ∑ m ∈ s, a k m * ∏ i, z i k ^ m i
  let x := fun k => α ^ (u k / 1)
  let y := fun k => f k / (x k)^N
  have eq : aeval (fun i => Seam.mk U (z i)) P = Seam.mk U f := by
    unfold P
    rw [map_sum]
    have aux : f = ∑ m ∈ s, (fun k => a k m) * ∏ i, z i ^ m i := by
      funext k
      simp only [f,Finset.sum_apply,Pi.mul_apply,Finset.prod_apply,Pi.pow_apply]
    rw [aux, map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [aeval_monomial, hbm m hm, map_mul, map_prod, map_pow]
    rw [Finsupp.prod_fintype _ _ (by simp)]
  change Scaled _ _ _ (aeval (fun i => Seam.mk U (z i)) P)
  rw [eq]
  refine ⟨Seam.mk U y, (mem_S g).mpr (slow_const g D ?_), ?_⟩
  · filter_upwards [hD.filter_mono g.up] with k hk
    simp only [y, x, Subfield.coe_div, val_pow, norm_div, norm_pow, ← pow_mul, Nat.div_one]
    exact (div_le_iff₀ (pow_pos (norm_pos_alpha ha) _)).mpr hk
  · change Seam.mk U f = (Seam.mk U x)^N * Seam.mk U y
    rw [← map_pow, ← map_mul]
    apply congrArg (Seam.mk U)
    funext k
    exact (mul_div_cancel₀ _ (pow_ne_zero N (pow_ne_zero _ ha))).symm

#print axioms move

end
end Fred

