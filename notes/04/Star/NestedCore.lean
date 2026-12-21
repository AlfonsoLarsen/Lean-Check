module

public import Star.NestedTail
public import Star.Affine
public import Star.MasksBounds

/-! Finite families of affine summands and multipliers. The selector is arbitrary. -/

@[expose] public section
open Filter Topology Height Seam SeamStar
namespace Star
noncomputable section

variable {ι : Type*} [Finite ι] {E : Subfield ℂ} {u : ℕ → ℕ} {α : E} {a b : ℕ}

theorem nested_pick (U : Ultrafilter ℕ) (σ : ℕ → ι) :
    ∃ i : ι, ∀ᶠ k in (U : Filter ℕ), σ k = i := by
  by_contra h
  have hav : ∀ᶠ k in (U : Filter ℕ), ∀ i, σ k ≠ i := by
    refine eventually_all.mpr fun i => not_frequently.mp ?_
    exact fun hf => h ⟨i, Ultrafilter.frequently_iff_eventually.mp hf⟩
  obtain ⟨k,hk⟩ := hav.exists
  exact hk (σ k) rfl

theorem nested_unit {P Q : ι → Polynomial E}
    (hP0 : ∀ i, (P i).eval 0 = 1) (hQ0 : ∀ i, (Q i).eval 0 = 1)
    (hu : StrictMono u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (σ : ℕ → ι) :
    Tendsto (fun k => ((α ^ u k *
      ((P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k)) / α ^ u k : E) : ℂ))
      atTop (𝓝 1) := by
  have ht : Tendsto (fun k => α ^ u k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := α) ha1).comp hu.tendsto_atTop
  have h (i : ι) : Tendsto (fun k =>
      (((P i).eval (α ^ u k) / (Q i).eval (α ^ u k) : E) : ℂ)) atTop (𝓝 1) := by
    have hp := (P i).continuous.continuousAt.tendsto.comp ht
    have hq := (Q i).continuous.continuousAt.tendsto.comp ht
    have h' := hp.div hq ((hQ0 i).trans_ne one_ne_zero)
    rw [hP0, hQ0, div_one] at h'
    exact (continuous_subtypeVal (p := fun x : ℂ => x ∈ E)).continuousAt.tendsto.comp h'
  simp only [mul_div_cancel_left₀ _ (pow_ne_zero _ ha)]
  intro t ht'
  have hev : ∀ᶠ k in atTop, ∀ i, (((P i).eval (α ^ u k) / (Q i).eval (α ^ u k) : E) : ℂ) ∈ t :=
    eventually_all.mpr fun i => (h i).eventually ht'
  exact (hev.mono fun k hk => hk (σ k))

theorem nested_core [NumberField E] (hab : b < a) (hb : 2 ≤ b) (hc : a.Coprime b)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    {P Q V T : ι → Polynomial E}
    (hP0 : ∀ i, (P i).eval 0 = 1) (hQ0 : ∀ i, (Q i).eval 0 = 1)
    (hV0 : ∀ i, (V i).eval 0 = 0) (hT0 : ∀ i, (T i).eval 0 = 1)
    (σ : ℕ → ι) (hn : ∀ k,
      1 + (V (σ k)).eval (α ^ u k) / (T (σ k)).eval (α ^ u k) ≠ 0)
    (s : E)
    (hs : (s:ℂ) = ∑' k, ((α ^ u k * ((P (σ k)).eval (α ^ u k) /
      (Q (σ k)).eval (α ^ u k)) * before
        (fun i => 1 + (V (σ i)).eval (α ^ u i) / (T (σ i)).eval (α ^ u i)) k : E) : ℂ)) :
    False := by
  let z := fun k => α ^ u k * ((P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k))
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
      ((logHeight₁ α + C) + (w+D)) * (u k:ℝ) := by
    rw [add_mul, add_mul, add_mul w]
    refine add_le_add ((logHeight₁_mul_le _ _).trans ?_) ((logHeight₁_add_le _ _).trans ?_)
    · rw [logHeight₁_pow, mul_comm]
      exact add_le_add le_rfl (hC _ _ (hp k))
    · rw [logHeight₁_one, add_zero]
      exact add_le_add (le_mul_of_one_le_right hw (by exact_mod_cast hp k)) (hD _ _ (hp k))
  refine affine_escape hab hb hc hu hp hl ha ha1 (nested_y s z G) z G
    (nested_rec s z G hn) (nested_height s z G hn
      (add_nonneg (add_nonneg (zero_le_logHeight₁ _) hc') (add_nonneg hw hd')) hh hp hr hl)
    (nested_limit ha ha1 hu hp hr hl s z G hn (nested_unit hP0 hQ0 hu ha ha1 σ) hG hs)
    one_ne_zero hlim ?_
  intro U g L j hj hrow n
  obtain ⟨i,hi⟩ := nested_pick U (fun k => σ (k+j))
  have h₁ : Seam.mk U (fun k => z (k+j)) = atom U α u j *
      Seam.mk U (fun k => (P i).eval (α ^ u (k+j)) / (Q i).eval (α ^ u (k+j))) := by
    unfold atom
    rw [← map_mul]
    apply mk_eq.mpr
    filter_upwards [hi] with k hk
    simp only [z, Pi.mul_apply, hk]
  have h₂ : Seam.mk U (fun k => G (k+j)) =
      Seam.mk U (fun k => 1 + (V i).eval (α ^ u (k+j)) / (T i).eval (α ^ u (k+j))) := by
    apply mk_eq.mpr
    filter_upwards [hi] with k hk
    simp only [G, hk]
  rw [h₁,h₂]
  exact ⟨(hrow n).mul (rat_grid hb hu ha1 (P i) (Q i) (hQ0 i) g L j hj hrow n).1
      (R_le_S g) (scale_S g ha1 _),
    (rat_grid hb hu ha1 (V i) (T i) (hT0 i) g L j hj hrow n).2⟩

end
end Star
