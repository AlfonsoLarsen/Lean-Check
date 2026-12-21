module

public import Star.Nested
public import Star.ProductMasks

/-! Affine sums with arbitrary finite masks and a first derivative
which only needs to be nonzero on infinitely many selected rows. -/

@[expose] public section
open Filter Topology Height Seam SeamStar Polynomial
namespace Star

variable {E : Subfield ℂ} {u : ℕ → ℕ} {α : E} {r : ℝ}

theorem nested_tail_error (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k) (hr : 1 < r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r))
    (s : E) (z G : ℕ → E) (hn : ∀ k, G k ≠ 0)
    {C : ℝ} (hC : 0 ≤ C) (hz : ∀ k, ‖(z k : ℂ)‖ ≤ C * ‖(α : ℂ)‖ ^ u k)
    (hG : Summable (fun k => ‖(G k:ℂ) - 1‖))
    (hs : (s:ℂ) = ∑' i, ((z i * before G i : E) : ℂ)) :
    Tendsto (fun k => (((nested_y s z G k - z k) / α ^ u k : E) : ℂ)) atTop (𝓝 0) := by
  obtain ⟨p,hp0,hp'⟩ := nested_before_limit G hn hG
  obtain ⟨D,hD⟩ := hp'.norm.bddAbove_range
  have hd : 0 ≤ D := (norm_nonneg _).trans (hD (Set.mem_range_self 0))
  let f := fun k => z k * before G k
  have hterm (k : ℕ) : ‖(f k : ℂ)‖ ≤ D * C * ‖(α : ℂ)‖ ^ u k := by
    unfold f
    rw [Subfield.coe_mul, norm_mul, mul_comm, mul_assoc]
    exact mul_le_mul (hD (Set.mem_range_self k)) (hz k) (norm_nonneg _) hd
  obtain ⟨B,hB⟩ := geometric_tail_bound (norm_nonneg _) ha1 hu _ (mul_nonneg hd hC) hterm
  have he (k : ℕ) : ‖(part s f k : ℂ)‖ ≤ B * ‖(α:ℂ)‖ ^ u k := by
    change ‖E.subtype (s - ∑ i ∈ Finset.range k, f i)‖ ≤ _
    rw [map_sub, map_sum, Subfield.subtype_apply, hs]
    exact hB k
  have hzero : Tendsto (fun k => ((part s f (k+1) / α ^ u k : E) : ℂ)) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ha1).comp
      (neighbor_gap hu hp hr hl)
    have hlim := hpow.const_mul B
    rw [mul_zero] at hlim
    refine squeeze_zero_norm (fun k => ?_) hlim
    rw [Subfield.coe_div, norm_div, val_pow, norm_pow]
    refine (div_le_div_of_nonneg_right (he (k+1)) (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
    dsimp only [Function.comp_apply]
    rw [pow_sub₀ _ (norm_pos_alpha ha).ne' (hu.monotone (Nat.le_succ k)), div_eq_mul_inv,
      mul_assoc]
  have h := hzero.div hp' hp0
  rw [zero_div] at h
  refine h.congr fun k => ?_
  simp only [Pi.div_apply]
  have hb : before G k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  have heq : part s f (k+1) = part s f k - z k * before G k := by
    rw [part, part, Finset.sum_range_succ, ← sub_sub]
  rw [← Subfield.coe_div, div_right_comm, heq, sub_div, mul_div_cancel_right₀ _ hb]
  rfl

variable {ι : Type*} [Finite ι] {a b : ℕ}
theorem nested_frequent_core [NumberField E] (hab : b < a) (hb : 2 ≤ b) (hc : a.Coprime b)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    {P Q V T : ι → Polynomial E}
    (hP0 : ∀ i, (P i).eval 0 = 0) (hQ0 : ∀ i, (Q i).eval 0 = 1)
    (hV0 : ∀ i, (V i).eval 0 = 0) (hT0 : ∀ i, (T i).eval 0 = 1)
    (σ : ℕ → ι) (hf : ∃ᶠ k in atTop, (P (σ k)).coeff 1 ≠ 0) (hn : ∀ k,
      1 + (V (σ k)).eval (α ^ u k) / (T (σ k)).eval (α ^ u k) ≠ 0)
    (s : E)
    (hs : (s:ℂ) = ∑' k, ((((P (σ k)).eval (α ^ u k) /
      (Q (σ k)).eval (α ^ u k)) * before
        (fun i => 1 + (V (σ i)).eval (α ^ u i) / (T (σ i)).eval (α ^ u i)) k : E) : ℂ)) :
    False := by
  let z := fun k => ((P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k))
  let G := fun k => 1 + (V (σ k)).eval (α ^ u k) / (T (σ k)).eval (α ^ u k)
  have hr : (1:ℝ) < (a:ℝ)/b := by
    rw [one_lt_div (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hab
  have hG : Summable (fun k => ‖(G k:ℂ) - 1‖) := by
    obtain ⟨C, _, hC⟩ := mask_term hV0 hT0 ha1
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _)
      (f := fun k => C * ‖(α:ℂ)‖ ^ u k) ?_
      (((summable_geometric_of_lt_one (norm_nonneg _) ha1).comp_injective hu.injective).mul_left C)
    intro k
    simp only [G,Subfield.coe_add, Subfield.coe_one, add_sub_cancel_left]
    exact hC (σ k) (u k)
  have hlim : Tendsto (fun k => (G k:ℂ)) atTop (𝓝 1) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hG.tendsto_atTop_zero
  obtain ⟨C,hc',hC⟩ := mask_height P Q α
  obtain ⟨D,hd',hD⟩ := mask_height V T α
  let w := (totalWeight E : ℝ) * Real.log 2
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)

  have hh (k : ℕ) : logHeight₁ (z k) + logHeight₁ (G k) ≤
      (C + (w+D)) * (u k:ℝ) := by
    rw [add_mul, add_mul w]
    refine add_le_add (hC (σ k) _ (hp k)) ((logHeight₁_add_le _ _).trans ?_)
    rw [logHeight₁_one, add_zero]
    exact add_le_add (le_mul_of_one_le_right hw (by exact_mod_cast hp k)) (hD _ _ (hp k))
  let t := fun k => (P (σ k)).coeff 1
  have ht : (Set.range t).Finite := (Set.finite_range (fun i => (P i).coeff 1)).subset
    (by rintro x ⟨k,rfl⟩; exact ⟨σ k,rfl⟩)
  refine affine_frequent hab hb hc hu hp hl ha ha1 (nested_y s z G) z G
    (nested_rec s z G hn) (nested_height s z G hn (add_nonneg hc' (add_nonneg hw hd'))
      hh hp hr hl) t ht ?_ hf hlim ?_
  · obtain ⟨M,hm,hM⟩ := mask_term hP0 hQ0 ha1
    have he := nested_tail_error ha ha1 hu hp hr hl s z G hn hm
      (fun k => hM (σ k) (u k)) hG hs
    have h := he.add (mask_lead_limit P Q hP0 hQ0 ha ha1 hu σ)
    rw [zero_add] at h
    refine h.congr (fun k => ?_)
    change (((nested_y s z G k - z k) / α ^ u k : E) : ℂ) +
      ((z k / α ^ u k - t k : E) : ℂ) = _
    rw [← Subfield.coe_add, ← add_sub_assoc, ← add_div, sub_add_cancel]
  · intro U g L j hj hrow n
    exact ⟨(mask_grid hb hu ha1 P Q hQ0 σ g L j hj hrow n).1,
      (mask_grid hb hu ha1 V T hT0 σ g L j hj hrow n).2⟩

/-- The two pairs of rational masks can vary jointly in any finite menu.
There is no periodicity assumption. -/
theorem nested_masks_frequent
    (P Q V T : ι → Polynomial ℂ)
    (hP : ∀ i n, IsAlgebraic ℚ ((P i).coeff n))
    (hQ : ∀ i n, IsAlgebraic ℚ ((Q i).coeff n))
    (hV : ∀ i n, IsAlgebraic ℚ ((V i).coeff n))
    (hT : ∀ i n, IsAlgebraic ℚ ((T i).coeff n))
    (hP0 : ∀ i, (P i).eval 0 = 0) (hQ0 : ∀ i, (Q i).eval 0 = 1)
    (hV0 : ∀ i, (V i).eval 0 = 0) (hT0 : ∀ i, (T i).eval 0 = 1)
    (α : ℂ) (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ)))
    (σ : ℕ → ι)
    (hf : ∃ᶠ k in atTop, (P (σ k)).coeff 1 ≠ 0)
    (_hpol : ∀ k, (Q (σ k)).eval (α ^ u k) ≠ 0 ∧ (T (σ k)).eval (α ^ u k) ≠ 0)
    (hG : ∀ k, 1 + (V (σ k)).eval (α ^ u k) / (T (σ k)).eval (α ^ u k) ≠ 0) :
    Transcendental ℚ (∑' k, ((P (σ k)).eval (α ^ u k) /
      (Q (σ k)).eval (α ^ u k)) *
        ∏ i ∈ Finset.range k, (1 + (V (σ i)).eval (α ^ u i) / (T (σ i)).eval (α ^ u i))) := by
  intro hsum
  let y := ∑' k, ((P (σ k)).eval (α ^ u k) /
    (Q (σ k)).eval (α ^ u k)) *
      ∏ i ∈ Finset.range k, (1 + (V (σ i)).eval (α ^ u i) / (T (σ i)).eval (α ^ u i))
  obtain ⟨E,hE,haE,hyE,⟨p,hp'⟩,⟨q,hq'⟩⟩ := mask_field
    (Sum.elim P V) (Sum.elim Q T)
    (by rintro (i|i); exact hP i; exact hV i)
    (by rintro (i|i); exact hQ i; exact hT i) α y ha hsum
  let _ : NumberField E := hE
  let x : E := ⟨α,haE⟩
  let s : E := ⟨y,hyE⟩
  have hx : x ≠ 0 := fun h => ha0 (congrArg E.subtype h)
  have hpe (i : ι) : (p (Sum.inl i)).eval 0 = 0 := by
    apply E.subtype.injective
    rw [map_zero, ← eval_zero_map, hp']
    exact hP0 i
  have hqe (i : ι) : (q (Sum.inl i)).eval 0 = 1 := by
    apply E.subtype.injective
    rw [map_one, ← eval_zero_map, hq']
    exact hQ0 i
  have hve (i : ι) : (p (Sum.inr i)).eval 0 = 0 := by
    apply E.subtype.injective
    rw [map_zero, ← eval_zero_map, hp']
    exact hV0 i
  have hte (i : ι) : (q (Sum.inr i)).eval 0 = 1 := by
    apply E.subtype.injective
    rw [map_one, ← eval_zero_map, hq']
    exact hT0 i
  have hgg (k : ℕ) : E.subtype (1 + (p (Sum.inr (σ k))).eval (x ^ u k) /
      (q (Sum.inr (σ k))).eval (x ^ u k)) =
      1 + (V (σ k)).eval (α ^ u k) / (T (σ k)).eval (α ^ u k) := by
    rw [map_add, map_one, map_div₀, ← eval_map_apply, ← eval_map_apply, hp', hq', map_pow]
    rfl
  obtain ⟨a,b,hab,hb,hc,heq⟩ := fixed_ratio_parts r hr hn
  rw [← heq] at hl
  refine nested_frequent_core hab hb hc hu hp hl hx ha1
    (P := fun i => p (.inl i)) (Q := fun i => q (.inl i))
    (V := fun i => p (.inr i)) (T := fun i => q (.inr i))
    hpe hqe hve hte σ ?_ ?_ s ?_
  · refine hf.mono fun k hk h => hk ?_
    have he : (p (Sum.inl (σ k))).map E.subtype = P (σ k) := hp' _
    rw [← he, coeff_map, h, map_zero]
  · intro k hk
    apply hG k
    rw [← hgg k, hk, map_zero]
  · change y = _
    unfold y
    refine tsum_congr fun k => ?_
    change _ = E.subtype (_ * before _ _)
    rw [map_mul, before, map_prod, map_div₀, ← eval_map_apply,
      ← eval_map_apply, hp', hq', map_pow]
    simp only [hgg]
    rfl

end Star
