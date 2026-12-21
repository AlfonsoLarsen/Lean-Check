module

public import AI.Signs

/-!
# The signed prefixes over a fixed number field

Common linear height bounds and geometric errors for both coordinates,
including their sum and difference. Each row changes just one of the latter.
-/

@[expose] public section
open Height Filter Topology
namespace SeamAI
noncomputable section

variable {E : Subfield ℂ} {a : E} {u : ℕ → ℕ} {σ : ℕ → E}

def prefP (a : E) (u : ℕ → ℕ) (k : ℕ) : E :=
  ∏ i ∈ Finset.range k, (1 + a ^ u i)

def prefT (a : E) (u : ℕ → ℕ) (σ : ℕ → E) (k : ℕ) : E :=
  ∑ i ∈ Finset.range k, σ i * a ^ u i * prefP a u i

def prefZ (a : E) (u : ℕ → ℕ) (σ : ℕ → E) (k : ℕ) : Fin 2 → E :=
  ![prefP a u k + prefT a u σ k, prefP a u k - prefT a u σ k]

theorem prefP_step (a : E) (u : ℕ → ℕ) (k : ℕ) :
    prefP a u (k+1) = prefP a u k * (1 + a ^ u k) :=
  Finset.prod_range_succ _ _

theorem prefT_step (a : E) (u : ℕ → ℕ) (σ : ℕ → E) (k : ℕ) :
    prefT a u σ (k+1) = prefT a u σ k + σ k * a ^ u k * prefP a u k :=
  Finset.sum_range_succ _ _

theorem prefZ_step (a : E) (u : ℕ → ℕ) (hs : ∀ k, σ k = 1 ∨ σ k = -1)
    (k : ℕ) (j : Fin 2) :
    prefZ a u σ (k+1) j = prefZ a u σ k j +
      if j = (if σ k = 1 then 0 else 1 : Fin 2) then 2 * prefP a u k * a ^ u k else 0 := by
  rcases hs k with h|h <;> fin_cases j <;>
    simp [prefZ, prefP_step, prefT_step, h, show (-1 : E) ≠ 1 by norm_num] <;> ring

theorem prefP_coe (a : E) (u : ℕ → ℕ) (k : ℕ) :
    (prefP a u k : ℂ) = signsPrefix (a : ℂ) u k := by
  change E.subtype (∏ i ∈ Finset.range k, (1 + a ^ u i)) = _
  simp only [map_prod, map_add, map_one, map_pow, Subfield.subtype_apply, signsPrefix]

theorem prefT_coe (a : E) (u : ℕ → ℕ) (σ : ℕ → E) (k : ℕ) :
    (prefT a u σ k : ℂ) =
      ∑ i ∈ Finset.range k, (σ i : ℂ) * (a : ℂ) ^ u i * signsPrefix (a : ℂ) u i := by
  change E.subtype (∑ i ∈ Finset.range k, σ i * a ^ u i * prefP a u i) = _
  simp only [map_sum, map_mul, map_pow, Subfield.subtype_apply, prefP_coe]

theorem prefP_ne (ha1 : ‖(a : ℂ)‖ < 1) (hp : ∀ k, 0 < u k) (k : ℕ) :
    prefP a u k ≠ 0 := by
  intro h
  have hne : signsPrefix (a : ℂ) u k ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => signs_factor_ne_zero ha1 hp i
  exact hne ((prefP_coe a u k).symm.trans (by rw [h, Subfield.coe_zero]))

theorem prefP_limit (ha1 : ‖(a : ℂ)‖ < 1) (hu : StrictMono u) :
    Tendsto (fun k => (prefP a u k : ℂ)) atTop (𝓝 (signsP (a : ℂ) u)) :=
  (signs_tendsto ha1 hu).congr fun k => (prefP_coe a u k).symm

theorem prefT_limit (ha1 : ‖(a : ℂ)‖ < 1) (hu : StrictMono u)
    (hs : ∀ k, σ k = 1 ∨ σ k = -1) :
    Tendsto (fun k => (prefT a u σ k : ℂ)) atTop
      (𝓝 (signsT (a : ℂ) u (fun i => (σ i : ℂ)))) := by
  have hS (k : ℕ) : (σ k : ℂ) = 1 ∨ (σ k : ℂ) = -1 := by
    rcases hs k with h|h <;> simp [h]
  exact (signs_summable ha1 hu hS).hasSum.tendsto_sum_nat.congr fun k => (prefT_coe a u σ k).symm

theorem prefZ_limit (ha1 : ‖(a : ℂ)‖ < 1) (hu : StrictMono u)
    (hs : ∀ k, σ k = 1 ∨ σ k = -1) (j : Fin 2) :
    Tendsto (fun k => (prefZ a u σ k j : ℂ)) atTop
      (𝓝 (signsUV (a : ℂ) u (fun i => (σ i : ℂ)) j)) := by
  fin_cases j
  · exact (prefP_limit ha1 hu).add (prefT_limit ha1 hu hs)
  · exact (prefP_limit ha1 hu).sub (prefT_limit ha1 hu hs)

theorem pref_budget [NumberField E] (a : E) (hs : ∀ k, σ k = 1 ∨ σ k = -1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    {r : ℝ} (hr : 1 < r) (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (prefP a u k) + logHeight₁ (prefT a u σ k) ≤
      C * (u k : ℝ) := by
  obtain ⟨U,hU⟩ := Kepler.Plan.masa_prefijo hp hr hl
  let w := (totalWeight E : ℝ) * Real.log 2
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  let A := (w + logHeight₁ a) * U
  have ha := zero_le_logHeight₁ a
  have hA : 0 ≤ A := mul_nonneg (add_nonneg hw ha) (Nat.cast_nonneg _)
  have hterm (i : ℕ) : logHeight₁ (1 + a ^ u i) ≤ (w + logHeight₁ a) * u i := by
    have h1 : (1 : ℝ) ≤ u i := by exact_mod_cast hp i
    refine (logHeight₁_add_le _ _).trans ?_
    rw [logHeight₁_one, add_zero, logHeight₁_pow, add_mul, mul_comm (logHeight₁ a)]
    exact add_le_add (le_mul_of_one_le_right hw h1) le_rfl
  have hpref (k : ℕ) : logHeight₁ (prefP a u k) ≤ A * (u k : ℝ) := by
    refine (logHeight₁_prod_le (Finset.range k) (fun i => 1 + a ^ u i)).trans
      ((Finset.sum_le_sum (s := Finset.range k) (fun i _ => hterm i)).trans ?_)
    unfold A
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hU k) (add_nonneg hw ha)
  have ht (k : ℕ) : logHeight₁ (σ k * a ^ u k * prefP a u k) ≤
      (logHeight₁ a + A) * (u k : ℝ) := by
    rw [add_mul]
    apply (logHeight₁_mul_le _ _).trans
    refine add_le_add ?_ (hpref k)
    rcases hs k with h|h <;> simp [h, logHeight₁_pow, mul_comm]
  obtain ⟨B,hB,hT⟩ := Seam.prefix_budget_of_bound 0 _ (add_nonneg ha hA) ht hu hp hr hl
  refine ⟨A+B, add_pos_of_nonneg_of_pos hA hB, fun k => ?_⟩
  rw [add_mul]
  exact add_le_add (hpref k) (by simpa only [prefT, zero_sub, logHeight₁_neg] using hT k)

/-- Uniform bound on both coordinates of the prefix error. -/
theorem prefZ_tail (ha1 : ‖(a : ℂ)‖ < 1) (hu : StrictMono u)
    (hs : ∀ k, σ k = 1 ∨ σ k = -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ k j,
      ‖(prefZ a u σ k j : ℂ) - signsUV (a : ℂ) u (fun i => (σ i : ℂ)) j‖ ≤
        C * ‖(a : ℂ)‖ ^ u k := by
  obtain ⟨B,hB⟩ := (prefP_limit ha1 hu).norm.bddAbove_range
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB (Set.mem_range_self 0))
  let v := signsUV (a : ℂ) u (fun i => (σ i : ℂ))
  have aux (j : Fin 2) : ∃ C : ℝ, ∀ k, ‖(prefZ a u σ k j : ℂ) - v j‖ ≤
      C * ‖(a : ℂ)‖ ^ u k := by
    let z := fun k => (prefZ a u σ k j : ℂ)
    let f := fun k => z (k+1) - z k
    have hf (k : ℕ) : ‖f k‖ ≤ 2 * B * ‖(a : ℂ)‖ ^ u k := by
      simp only [f, z, prefZ_step a u hs k j, Subfield.coe_add, add_sub_cancel_left]
      generalize (if σ k = 1 then 0 else 1 : Fin 2) = i
      split
      · change ‖E.subtype (2 * prefP a u k * a ^ u k)‖ ≤ _
        rw [map_mul, map_mul, map_pow, map_ofNat, norm_mul, norm_mul, norm_pow]
        norm_num
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hB (Set.mem_range_self k)) (by norm_num))
            (pow_nonneg (norm_nonneg _) _)
      · simp only [Subfield.coe_zero, norm_zero]
        positivity
    have hsum := Summable.of_norm_bounded
      (((summable_geometric_of_lt_one (norm_nonneg _) ha1).comp_injective hu.injective).mul_left
        (2 * B)) hf
    have hpartial (k : ℕ) : ∑ i ∈ Finset.range k, f i = z k - z 0 :=
      Finset.sum_range_sub z k
    have hlim := hsum.hasSum.tendsto_sum_nat
    simp only [hpartial] at hlim
    have heq : ∑' k, f k = v j - z 0 :=
      tendsto_nhds_unique hlim ((prefZ_limit ha1 hu hs j).sub_const (z 0))
    obtain ⟨C,hC⟩ := Seam.geometric_tail_bound (norm_nonneg _) ha1 hu f
      (mul_nonneg zero_le_two hb) hf
    refine ⟨C, fun k => ?_⟩
    have h := hC k
    rw [heq, hpartial, sub_sub_sub_cancel_right, norm_sub_rev] at h
    exact h
  obtain ⟨C,hC⟩ := aux 0
  obtain ⟨D,hD⟩ := aux 1
  refine ⟨1 + |C| + |D|, by positivity, fun k j => ?_⟩
  fin_cases j
  · exact (hC k).trans (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self C, abs_nonneg D]) (by positivity))
  · exact (hD k).trans (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self D, abs_nonneg C]) (by positivity))

theorem prefZ_tail_shift (ha1 : ‖(a : ℂ)‖ < 1) (hu : StrictMono u)
    (hs : ∀ k, σ k = 1 ∨ σ k = -1) (hp : ∀ k, 0 < u k)
    {r : ℝ} (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r))
    {d J w : ℕ} (hd : 0 < d) (hw : (w : ℝ) / d < r ^ J) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ j,
      ‖(prefZ a u σ (k+J) j : ℂ) - signsUV (a : ℂ) u (fun i => (σ i : ℂ)) j‖ ≤
        C * ‖(a : ℂ)‖ ^ (u k / d * w) := by
  obtain ⟨C,hC,h⟩ := prefZ_tail ha1 hu hs
  refine ⟨C,hC,?_⟩
  have hw' : 1 / (d : ℝ) * w < r ^ J := by rwa [one_div, inv_mul_eq_div]
  have h1 := (Kepler.Moving.quotient_ratio hu hp hd).mul_const (w : ℝ)
  have h2 := Kepler.Moving.ratio_steps hp hl J
  obtain ⟨mid,hlo,hhi⟩ := exists_between hw'
  filter_upwards [h1.eventually (gt_mem_nhds hlo), h2.eventually (lt_mem_nhds hhi)] with k hk1 hk2
  have hk : ((u k / d : ℕ) : ℝ) / u k * w < (u (k+J) : ℝ) / u k := lt_trans hk1 hk2
  intro j
  apply (h (k+J) j).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_of_le_one (norm_nonneg _) ha1.le
  rw [div_mul_eq_mul_div] at hk
  rw [div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr (hp k))] at hk
  exact_mod_cast hk.le

theorem prefZ_tail_next (ha1 : ‖(a : ℂ)‖ < 1) (hu : StrictMono u)
    (hs : ∀ k, σ k = 1 ∨ σ k = -1) (hp : ∀ k, 0 < u k)
    {A b L i : ℕ} (hab : b < A) (hb : 2 ≤ b)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((A : ℝ) / b)))
    (hL : 1 ≤ L) (hi : i ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, ∀ j,
      ‖(prefZ a u σ (k+(i+1)) j : ℂ) - signsUV (a : ℂ) u (fun e => (σ e : ℂ)) j‖ ≤
        C * ‖(a : ℂ)‖ ^ (u k / b ^ (L+1) * (b * (A^i * b^(L-i)) + 1)) := by
  have hb0 : 0 < b := by omega
  apply prefZ_tail_shift ha1 hu hs hp hl (pow_pos hb0 (L+1))
  have hbase : 2 ≤ A^i * b^(L-i) := by
    have hpow : b ≤ b ^ L := le_self_pow₀ (by omega) (by omega)
    rw [show L = i + (L-i) by omega, pow_add] at hpow
    exact (hb.trans hpow).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab.le _))
  have hstrict : b * (A^i * b^(L-i)) + 1 < A^(i+1) * b^(L-i) := by
    rw [pow_succ', mul_assoc A]
    have h := Nat.mul_le_mul_right (A^i * b^(L-i)) hab
    rw [Nat.succ_mul] at h
    omega
  have hid : b ^ (L+1) = b^(i+1) * b^(L-i) := by
    rw [← pow_add, show i + 1 + (L-i) = L+1 by omega]
  refine (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr (pow_pos hb0 (L+1)))).mpr
    (show ((b * (A^i * b^(L-i)) + 1 : ℕ) : ℝ) < ((A^(i+1) * b^(L-i) : ℕ) : ℝ)
      by exact_mod_cast hstrict) |>.trans_eq ?_
  rw [hid, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _
    (Nat.cast_ne_zero.mpr (pow_pos hb0 (L-i)).ne'), Nat.cast_pow, Nat.cast_pow, div_pow]

/-- The active coordinate uses only the two current state coordinates. -/
theorem prefZ_step_sum (a : E) (u : ℕ → ℕ) (hs : ∀ k, σ k = 1 ∨ σ k = -1)
    (k : ℕ) (j : Fin 2) :
    prefZ a u σ (k+1) j = prefZ a u σ k j +
      if j = (if σ k = 1 then 0 else 1 : Fin 2) then
        (prefZ a u σ k 0 + prefZ a u σ k 1) * a ^ u k else 0 := by
  have h : prefZ a u σ k 0 + prefZ a u σ k 1 = 2 * prefP a u k := by
    change prefP a u k + prefT a u σ k + (prefP a u k - prefT a u σ k) = _
    ring
  rw [h]
  exact prefZ_step a u hs k j

theorem prefZ_budget [NumberField E] (a : E) (hs : ∀ k, σ k = 1 ∨ σ k = -1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    {r : ℝ} (hr : 1 < r) (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (prefZ a u σ k 0) + logHeight₁ (prefZ a u σ k 1) ≤
      C * (u k : ℝ) := by
  obtain ⟨C,hC,h⟩ := pref_budget a hs hu hp hr hl
  let w := (totalWeight E : ℝ) * Real.log 2
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  refine ⟨2 * (w + C), by positivity, fun k => ?_⟩
  change logHeight₁ (prefP a u k + prefT a u σ k) +
    logHeight₁ (prefP a u k - prefT a u σ k) ≤ _
  apply (add_le_add (logHeight₁_add_le _ _) (logHeight₁_sub_le _ _)).trans
  have h1 : (1 : ℝ) ≤ u k := by exact_mod_cast hp k
  have h2 := le_mul_of_one_le_right hw h1
  unfold w at *
  linarith only [h2, h k]

end
end SeamAI
