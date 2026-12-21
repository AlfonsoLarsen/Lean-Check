module

public import Star.ProductWindow
public import Star.ProductData
public import Star.Masks

/-! Products of a finite family of arbitrary univariate rational functions.
Only infinitely many selected masks need have a nonzero linear coefficient. -/

@[expose] public section
open Seam SeamStar Filter Topology Polynomial Height

namespace Star

variable {ι : Type*} [Finite ι]
variable {E : Subfield ℂ} {α : E} {u : ℕ → ℕ}

lemma mask_lead_limit (P Q : ι → Polynomial E)
    (hP0 : ∀ i, (P i).eval 0 = 0) (hQ0 : ∀ i, (Q i).eval 0 = 1)
    (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (hu : StrictMono u) (σ : ℕ → ι) :
    Tendsto (fun k => ((((P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k)) /
      α ^ u k - (P (σ k)).coeff 1 : E) : ℂ)) atTop (𝓝 0) := by
  let f := fun i k => ((P i).eval (α ^ u k) / (Q i).eval (α ^ u k)) /
    α ^ u k - (P i).coeff 1
  have ht : Tendsto (fun k => α ^ u k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := α) ha1).comp hu.tendsto_atTop
  have hlim (i : ι) : Tendsto (fun k => (f i k : ℂ)) atTop (𝓝 0) := by
    have hd : (P i).divX.eval 0 = (P i).coeff 1 := by
      rw [← coeff_zero_eq_eval_zero, coeff_divX]
    have h := (((P i).divX.continuous.tendsto 0).comp ht).div
      (((Q i).continuous.tendsto 0).comp ht) ((hQ0 i).trans_ne one_ne_zero)
    rw [hd,hQ0,div_one] at h
    have he : P i = (P i).divX * X := by
      simpa only [coeff_zero_eq_eval_zero, hP0, map_zero, add_zero] using
        (divX_mul_X_add (P i)).symm
    have ht' : Tendsto (f i) atTop (𝓝 0) := by
      have h' := h.sub_const ((P i).coeff 1)
      rw [sub_self] at h'
      refine h'.congr (fun k => ?_)
      simp only [Pi.div_apply, Function.comp_apply, f]
      rw [div_right_comm, congrArg (eval (α ^ u k)) he, eval_mul, eval_X,
        mul_div_cancel_right₀ _ (pow_ne_zero _ ha)]
    exact (continuous_subtypeVal (p := fun a : ℂ => a ∈ E)).continuousAt.tendsto.comp ht'
  refine tendsto_iff_forall_eventually_mem.mpr fun s hs => ?_
  have hall : ∀ᶠ k in atTop, ∀ i, (f i k : ℂ) ∈ s :=
    Filter.eventually_all.mpr fun i => (hlim i).eventually hs
  exact hall.mono fun k hk => hk (σ k)

lemma mask_plus_limit {z : ℕ → E} (ha1 : ‖(α:ℂ)‖ < 1)
    (hu : StrictMono u) {C : ℝ} (hz : ∀ k, ‖(z k : ℂ)‖ ≤ C * ‖(α:ℂ)‖ ^ u k) :
    Tendsto (fun k => ((1 + z k : E) : ℂ)) atTop (𝓝 1) := by
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ha1).comp
    hu.tendsto_atTop).const_mul C
  rw [mul_zero] at ht
  have hx : Tendsto (fun k => (z k : ℂ)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hz ht)
  simpa only [Subfield.coe_add, Subfield.coe_one, add_zero] using hx.const_add (1:ℂ)

variable [NumberField E]

lemma mask_grid {b : ℕ} (hb : 2 ≤ b) (hu : StrictMono u) (ha1 : ‖(α : ℂ)‖ < 1)
    (P Q : ι → Polynomial E) (hQ0 : ∀ i, (Q i).eval 0 = 1)
    (σ : ℕ → ι) {U : Ultrafilter ℕ} (g : Frame U u)
    (L j : ℕ) (hj : j ≤ L) (hrow : Row g α b L j) (n : ℕ) :
    Approx (R g E) (S g E) (scale U α u (b^(L+1))) b n
      (Seam.mk U (fun k => (P (σ (k+j))).eval (α^u (k+j)) /
        (Q (σ (k+j))).eval (α^u (k+j)))) ∧
    Approx (R g E) (S g E) (scale U α u (b^(L+1))) b n
      (Seam.mk U (fun k => 1 + (P (σ (k+j))).eval (α^u (k+j)) /
        (Q (σ (k+j))).eval (α^u (k+j)))) := by
  obtain ⟨i,hi⟩ := (Ultrafilter.eventually_exists_iff (f := U)
    (P := fun i k => σ (k+j) = i)).mp (Eventually.of_forall fun _ => ⟨_,rfl⟩)
  let z := fun i k => (P i).eval (α^u (k+j)) / (Q i).eval (α^u (k+j))
  have he : Seam.mk U (fun k => z (σ (k+j)) k) = Seam.mk U (z i) :=
    mk_eq.mpr (hi.mono fun k hk => congrArg (fun i => z i k) hk)
  have hz := (rat_grid hb hu ha1 (P i) (Q i) (hQ0 i) g L j hj hrow n).1
  change Approx _ _ _ _ _ (Seam.mk U (z i)) at hz
  rw [← he] at hz
  exact ⟨hz, Approx.one.add hz⟩

theorem product_masks_impossible {a b : ℕ} (hab : b < a) (hb : 2 ≤ b) (hc : a.Coprime b)
    (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (P Q : ι → Polynomial E)
    (hP0 : ∀ i, (P i).eval 0 = 0) (hQ0 : ∀ i, (Q i).eval 0 = 1)
    (σ : ℕ → ι)
    (hn : ∀ k, 1 + (P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k) ≠ 0)
    (hf : ∃ᶠ k in atTop, (P (σ k)).coeff 1 ≠ 0)
    (s : E) (hs : (s : ℂ) = ∏' k, (1 +
      (((P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k) : E) : ℂ))) : False := by
  let z := fun k => (P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k)
  let t := fun k => (P (σ k)).coeff 1
  have hr : (1:ℝ) < a / (b:ℝ) :=
    (one_lt_div (by exact_mod_cast (show 0 < b by omega))).mpr (by exact_mod_cast hab)
  obtain ⟨T,hT,hh⟩ := mask_height P Q α
  obtain ⟨B,hB,hbound⟩ := mask_term hP0 hQ0 ha1
  have hz (k : ℕ) : ‖(z k : ℂ)‖ ≤ B * ‖(α:ℂ)‖ ^ u k := hbound (σ k) (u k)
  obtain ⟨Y,hrec,hy,he⟩ := product_data_error hu hp hr hl ha ha1 z hn hT
    (fun k => hh (σ k) (u k) (hp k)) hB hz s hs
  have ht : (Set.range t).Finite := (Set.finite_range (fun i => (P i).coeff 1)).subset
    (by rintro x ⟨k,rfl⟩; exact ⟨σ k,rfl⟩)
  refine affine_frequent hab hb hc hu hp hl ha ha1 Y z (fun k => 1 + z k) hrec hy t ht ?_
    hf (mask_plus_limit ha1 hu hz) (fun g => mask_grid hb hu ha1 P Q hQ0 σ g)
  have h := he.add (mask_lead_limit P Q hP0 hQ0 ha ha1 hu σ)
  rw [zero_add] at h
  refine h.congr (fun k => ?_)
  change (((Y k - z k) / α ^ u k : E) : ℂ) + ((z k / α ^ u k - t k : E) : ℂ) = _
  rw [← Subfield.coe_add, ← add_sub_assoc, ← add_div, sub_add_cancel]


/-- A product of rational factors, with any finite menu and any selector.
Every selected denominator and factor must be nonzero. Infinitely many
nonzero first derivatives suffice, with no equality assumption on their values. -/
theorem product_masks (P Q : ι → Polynomial ℂ)
    (hP : ∀ i n, IsAlgebraic ℚ ((P i).coeff n))
    (hQ : ∀ i n, IsAlgebraic ℚ ((Q i).coeff n))
    (hP0 : ∀ i, (P i).eval 0 = 0) (hQ0 : ∀ i, (Q i).eval 0 = 1)
    (α : ℂ) (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ)))
    (σ : ℕ → ι)
    (_hpol : ∀ k, (Q (σ k)).eval (α ^ u k) ≠ 0)
    (hne : ∀ k, 1 + (P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k) ≠ 0)
    (hf : ∃ᶠ k in atTop, (P (σ k)).coeff 1 ≠ 0) :
    Transcendental ℚ (∏' k, (1 + (P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k))) := by
  intro hsum
  let y := ∏' k, (1 + (P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k))
  obtain ⟨E,hE,haE,hyE,⟨p,hpP⟩,⟨q,hqQ⟩⟩ := mask_field P Q hP hQ α y ha hsum
  let x : E := ⟨α,haE⟩
  let s : E := ⟨y,hyE⟩
  have hx : x ≠ 0 := fun e => ha0 (congrArg E.subtype e)
  have hpz (i) : (p i).eval 0 = 0 := by
    apply E.subtype.injective
    rw [map_zero, ← eval_zero_map, hpP, hP0]
  have hqz (i) : (q i).eval 0 = 1 := by
    apply E.subtype.injective
    rw [map_one, ← eval_zero_map, hqQ, hQ0]
  have he (k) : (↑((p (σ k)).eval (x ^ u k) / (q (σ k)).eval (x ^ u k)) : ℂ) =
      (P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k) := by
    change E.subtype ((p (σ k)).eval (x ^ u k) / (q (σ k)).eval (x ^ u k)) = _
    rw [map_div₀, ← eval_map_apply, ← eval_map_apply, hpP, hqQ, map_pow]
    rfl
  obtain ⟨a,b,hab,hb,hc,hq⟩ := fixed_ratio_parts r hr hn
  rw [← hq] at hl
  refine product_masks_impossible hab hb hc hu hp hl hx ha1 p q hpz hqz σ ?_ ?_ s ?_
  · intro k h
    apply hne k
    rw [← he, ← Subfield.coe_one E, ← Subfield.coe_add, h, Subfield.coe_zero]
  · refine hf.mono fun k hk h => hk ?_
    rw [← hpP, coeff_map, h, map_zero]
  · change y = _
    exact tprod_congr fun k => congrArg (fun z : ℂ => 1+z) (he k).symm

end Star
