module
public import Rows.Basic
public import Star.MasksBounds
public import Star.ProductTail
public import AI.Limit

/-!
Analytic and arithmetic bounds for the corner's rows.
The masks are evaluated at powers with exponent at least two.
The estimates use neither an algebraicity hypothesis on the limits nor
any assertion of independence.
-/

@[expose] public section
open Height Filter Topology Polynomial
namespace RowAI
noncomputable section

variable {E : Subfield ℂ} {α : E} {u : ℕ → ℕ} {i : ℕ}

private def num (a : E) (i : ℕ) : Polynomial E :=
  (1 - (X * C a⁻¹)^i) * (1 - (C a * X)^i)

private def den (E : Subfield ℂ) (i : ℕ) : Polynomial E :=
  (1 - X^i)^2

private lemma quotient_eq (a : E) (i : ℕ) (x : E) :
    (num a i).eval x / (den E i).eval x = rowMask a i x := by
  simp only [num, den, eval_mul, eval_sub, eval_pow, eval_C, eval_X, eval_one,
    rowMask, div_eq_mul_inv]

/-- Logarithmic height of the strict prefix, uniformly in its cut. -/
theorem rowPref_budget [NumberField E] (α : E)
    (hp : ∀ k, 2 ≤ u k)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((3:ℝ)/2))) (i : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (rowPref α u i k) ≤ C * (u k : ℝ) := by
  have hp' (k : ℕ) : 0 < u k := lt_of_lt_of_le (by decide) (hp k)
  obtain ⟨U,hU⟩ := Kepler.Plan.masa_prefijo hp' (by norm_num : (1:ℝ) < 3/2) hl
  obtain ⟨T,hT,hh⟩ := SeamStar.mask_height (fun _ : Unit => num α i) (fun _ => den E i) α
  have hterm (l : ℕ) : logHeight₁ (rowMask α i (α ^ u l)) ≤ T * u l := by
    rw [← quotient_eq]
    exact hh () (u l) (hp' l)
  refine ⟨T * U + 1, by positivity, fun k => ?_⟩
  exact (logHeight₁_prod_le (Finset.range k) (fun l => rowMask α i (α ^ u l))).trans
    ((Finset.sum_le_sum (s := Finset.range k) (fun l _ => hterm l)).trans (by
      rw [← Finset.mul_sum, add_mul, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hU k) hT).trans
        (le_add_of_nonneg_right (by positivity))))

theorem rowMask_coe (α : E) (i : ℕ) (x : E) :
    ((rowMask α i x : E) : ℂ) = rowMask (α : ℂ) i (x : ℂ) := by
  change E.subtype (rowMask α i x) = _
  simp only [rowMask, map_div₀, map_mul, map_sub, map_one, map_pow, Subfield.subtype_apply]

theorem rowPref_coe (α : E) (u : ℕ → ℕ) (i k : ℕ) :
    ((rowPref α u i k : E) : ℂ) = rowPref (α : ℂ) u i k := by
  change E.subtype (rowPref α u i k) = _
  simp only [rowPref, map_prod, Subfield.subtype_apply, rowMask_coe, Seam.val_pow]

section Complex
variable {a : ℂ}

private lemma one_sub_pow_ne {z : ℂ} (hz : ‖z‖ < 1) (hi : 0 < i) :
    1 - z ^ i ≠ 0 := by
  intro he
  have hsmall : ‖z ^ i‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz hi.ne'
  rw [← sub_eq_zero.mp he, norm_one] at hsmall
  exact lt_irrefl _ hsmall

theorem rowMask_ne (ha1 : ‖a‖ < 1) {n : ℕ} (hn : 2 ≤ n) (hi : 0 < i) :
    rowMask a i (a ^ n) ≠ 0 := by
  have hp : ‖a ^ n‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ha1 (by omega)
  have hm : ‖a * a ^ n‖ < 1 := by
    rw [← pow_succ', norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ha1 (by omega)
  have hd : ‖a ^ n / a‖ < 1 := by
    by_cases ha : a = 0
    · simp [ha]
    · have he : a ^ (n-1) = a ^ n / a := by
        rw [pow_sub₀ _ ha (show 1 ≤ n by omega), pow_one, div_eq_mul_inv]
      rw [← he, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) ha1 (by omega)
  exact div_ne_zero (mul_ne_zero (one_sub_pow_ne hd hi) (one_sub_pow_ne hm hi))
    (pow_ne_zero _ (one_sub_pow_ne hp hi))

theorem rowMask_bound (ha1 : ‖a‖ < 1) (hp : ∀ k, 2 ≤ u k) (hi : 0 < i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖rowMask a i (a ^ u k) - 1‖ ≤ C * ‖a‖ ^ u k := by
  let F : Subfield ℂ := ⊤
  let b : F := ⟨a, by simp [F]⟩
  have hP0 : (num b i - den F i).eval 0 = 0 := by
    simp [num, den, zero_pow hi.ne']
  have hQ0 : (den F i).eval 0 = 1 := by
    simp [den, zero_pow hi.ne']
  obtain ⟨C,hC,h⟩ := Seam.series_term_bound (α := b) hP0 hQ0 ha1
  refine ⟨C,hC,fun k => ?_⟩
  have hd : (den F i).eval (b ^ u k) ≠ 0 := by
    intro e
    have h' : rowMask a i (a ^ u k) = 0 := by
      have hb : rowMask b i (b ^ u k) = 0 := by rw [← quotient_eq, e, div_zero]
      have he := congrArg F.subtype hb
      simpa only [Subfield.subtype_apply, rowMask_coe, Seam.val_pow, Subfield.coe_zero] using he
    exact rowMask_ne ha1 (hp k) hi h'
  have h' := h (u k)
  rw [eval_sub, sub_div, div_self hd, quotient_eq, Subfield.coe_sub, Subfield.coe_one,
    rowMask_coe, Seam.val_pow] at h'
  exact h'

theorem rowMask_summable (ha1 : ‖a‖ < 1) (hu : StrictMono u) (hp : ∀ k, 2 ≤ u k)
    (hi : 0 < i) : Summable (fun k => ‖rowMask a i (a ^ u k) - 1‖) := by
  obtain ⟨B,_,h⟩ := rowMask_bound ha1 hp hi
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h
    (((summable_geometric_of_lt_one (norm_nonneg _) ha1).comp_injective hu.injective).mul_left B)

theorem rowValue_ne (ha1 : ‖a‖ < 1) (hu : StrictMono u) (hp : ∀ k, 2 ≤ u k)
    (hi : 0 < i) : rowValue a u i ≠ 0 := by
  let z := fun k => rowMask a i (a ^ u k) - 1
  have he (k : ℕ) : 1 + z k = rowMask a i (a ^ u k) := add_sub_cancel _ _
  have hn (k : ℕ) : 1 + z k ≠ 0 := by rw [he]; exact rowMask_ne ha1 (hp k) hi
  simpa only [he, rowValue] using
    tprod_one_add_ne_zero_of_summable (f := z) hn (rowMask_summable ha1 hu hp hi)

theorem rowValue_hasProd (ha1 : ‖a‖ < 1) (hu : StrictMono u) (hp : ∀ k, 2 ≤ u k)
    (hi : 0 < i) : HasProd (fun k => rowMask a i (a ^ u k)) (rowValue a u i) := by
  let z := fun k => rowMask a i (a ^ u k) - 1
  have he (k : ℕ) : 1 + z k = rowMask a i (a ^ u k) := add_sub_cancel _ _
  simpa only [he, rowValue] using
    (multipliable_one_add_of_summable (f := z) (rowMask_summable ha1 hu hp hi)).hasProd

end Complex

theorem rowPref_tendsto (ha1 : ‖(α:ℂ)‖ < 1) (hu : StrictMono u) (hp : ∀ k, 2 ≤ u k)
    (hi : 0 < i) : Tendsto (fun k => ((rowPref α u i k : E) : ℂ)) atTop (𝓝 (rowValue α u i)) :=
  (rowValue_hasProd ha1 hu hp hi).tendsto_prod_nat.congr fun k => (rowPref_coe α u i k).symm

theorem rowPref_bound (ha1 : ‖(α:ℂ)‖ < 1) (hu : StrictMono u) (hp : ∀ k, 2 ≤ u k)
    (hi : 0 < i) : ∃ C : ℝ, 0 < C ∧ ∀ k, ‖((rowPref α u i k : E) : ℂ)‖ ≤ C := by
  obtain ⟨B,hB⟩ := (rowPref_tendsto ha1 hu hp hi).norm.bddAbove_range
  exact ⟨max 1 B, zero_lt_one.trans_le (le_max_left ..),
    fun k => (hB (Set.mem_range_self k)).trans (le_max_right ..)⟩

theorem rowPref_ne (ha1 : ‖(α:ℂ)‖ < 1) (hp : ∀ k, 2 ≤ u k) (hi : 0 < i)
    (k : ℕ) : rowPref α u i k ≠ 0 := by
  intro he
  have h := rowPref_coe α u i k
  rw [he, Subfield.coe_zero] at h
  exact (Finset.prod_ne_zero_iff.mpr (fun j _ => rowMask_ne ha1 (hp j) hi)) h.symm

theorem rowPref_tail (ha1 : ‖(α:ℂ)‖ < 1) (hu : StrictMono u) (hp : ∀ k, 2 ≤ u k)
    (hi : 0 < i) : ∃ C : ℝ, 0 < C ∧ ∀ k,
      ‖((rowPref α u i k : E) : ℂ) - rowValue α u i‖ ≤ C * ‖(α:ℂ)‖ ^ u k := by
  obtain ⟨B,hB,hb⟩ := rowMask_bound ha1 hp hi
  obtain ⟨C,hC,hc⟩ := Star.product_geometric_tail hu (norm_nonneg _) ha1 hB
    (fun k => rowMask (α:ℂ) i ((α:ℂ) ^ u k) - 1) hb
  obtain ⟨D,hD,hd⟩ := rowPref_bound ha1 hu hp hi
  refine ⟨D * C + 1, by positivity, fun k => ?_⟩
  let f := fun n => rowMask (α:ℂ) i ((α:ℂ) ^ u n)
  have hk := hc k
  simp only [add_sub_cancel] at hk
  have he : rowValue α u i = ((rowPref α u i k : E) : ℂ) * ∏' n, f (n+k) := by
    rw [rowPref_coe]
    exact (HasProd.prod_range_mul (f := f) (k := k) hk.1).tprod_eq
  rw [he, norm_sub_rev, ← mul_sub_one, norm_mul]
  exact (mul_le_mul (hd k) hk.2 (norm_nonneg _) hD.le).trans
    (by rw [← mul_assoc, add_mul]; exact le_add_of_nonneg_right (by positivity))

/-- Every weight below the limiting frequency of a shifted cut yields
a common bound in the refined scale. -/
theorem rowPref_tail_shift (ha1 : ‖(α:ℂ)‖ < 1) (hu : StrictMono u) (hp : ∀ k, 2 ≤ u k)
    (hi : 0 < i) {r : ℝ}
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r))
    {d J w : ℕ} (hd : 0 < d) (hw : (w : ℝ) / d < r ^ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      ‖((rowPref α u i (k+J) : E) : ℂ) - rowValue α u i‖ ≤ C * ‖(α:ℂ)‖ ^ (u k / d * w) := by
  have hp' (k : ℕ) : 0 < u k := lt_of_lt_of_le (by decide) (hp k)
  obtain ⟨C,hC,h⟩ := rowPref_tail ha1 hu hp hi
  refine ⟨C,hC,?_⟩
  have hw' : 1 / (d : ℝ) * w < r ^ J := by rwa [one_div, inv_mul_eq_div]
  have h1 := (Kepler.Moving.quotient_ratio hu hp' hd).mul_const (w : ℝ)
  have h2 := Kepler.Moving.ratio_steps hp' hl J
  obtain ⟨mid,hlo,hhi⟩ := exists_between hw'
  filter_upwards [h1.eventually (gt_mem_nhds hlo), h2.eventually (lt_mem_nhds hhi)] with k hk1 hk2
  have hk : ((u k / d : ℕ) : ℝ) / u k * w < (u (k+J) : ℝ) / u k := lt_trans hk1 hk2
  apply (h (k+J)).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_of_le_one (norm_nonneg _) ha1.le
  rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr (hp' k))] at hk
  exact_mod_cast hk.le

open Seam Kepler.Moving in
/-- An exact rational polynomial relation on the row values has
exponentially small evaluation on a common shifted prefix. -/
theorem row_scaled {U : Ultrafilter ℕ} (g : Frame U u) (ha : α ≠ 0)
    (ha1 : ‖(α:ℂ)‖ < 1) (hp : ∀ k, 2 ≤ u k) {r : ℝ}
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r))
    {ι : Type} [Fintype ι] (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    {J d w : ℕ} (hd : 0 < d) (hw : (w : ℝ) / d < r ^ J)
    [CharZero (H U E)] (P : MvPolynomial ι ℚ)
    (hF : MvPolynomial.aeval (fun i => rowValue (α:ℂ) u (s i)) P = 0) :
    Scaled (S g E) (scale U α u d) w
      (MvPolynomial.aeval (fun i => Seam.mk U (fun k => rowPref α u (s i) (k+J))) P) := by
  choose C _ hC using fun i => rowPref_tail_shift ha1 g.mono hp (hs i) hl hd hw
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  apply SeamAI.signs_scaled_limit g ha ha1 hd (C := B)
    (z := fun i k => rowPref α u (s i) (k+J)) _ P hF
  intro i
  filter_upwards [hC i] with k hk
  exact hk.trans (mul_le_mul_of_nonneg_right (hB (Set.mem_range_self i)) (by positivity))

end
end RowAI
