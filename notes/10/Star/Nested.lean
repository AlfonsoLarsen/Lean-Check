module

public import Star.NestedCore

/-! Closed transcendence statements for nested sums and varying rational multipliers. -/

@[expose] public section
open Filter Topology Height Seam SeamStar Polynomial
namespace Star

/-- The two pairs of rational masks can vary jointly in any finite menu.
There is no periodicity assumption. -/
theorem nested_masks {ι : Type*} [Finite ι]
    (P Q V T : ι → Polynomial ℂ)
    (hP : ∀ i n, IsAlgebraic ℚ ((P i).coeff n))
    (hQ : ∀ i n, IsAlgebraic ℚ ((Q i).coeff n))
    (hV : ∀ i n, IsAlgebraic ℚ ((V i).coeff n))
    (hT : ∀ i n, IsAlgebraic ℚ ((T i).coeff n))
    (hP0 : ∀ i, (P i).eval 0 = 1) (hQ0 : ∀ i, (Q i).eval 0 = 1)
    (hV0 : ∀ i, (V i).eval 0 = 0) (hT0 : ∀ i, (T i).eval 0 = 1)
    (α : ℂ) (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ)))
    (σ : ℕ → ι)
    (_hpol : ∀ k, (Q (σ k)).eval (α ^ u k) ≠ 0 ∧ (T (σ k)).eval (α ^ u k) ≠ 0)
    (hG : ∀ k, 1 + (V (σ k)).eval (α ^ u k) / (T (σ k)).eval (α ^ u k) ≠ 0) :
    Transcendental ℚ (∑' k, α ^ u k * ((P (σ k)).eval (α ^ u k) /
      (Q (σ k)).eval (α ^ u k)) *
        ∏ i ∈ Finset.range k, (1 + (V (σ i)).eval (α ^ u i) / (T (σ i)).eval (α ^ u i))) := by
  intro hsum
  let y := ∑' k, α ^ u k * ((P (σ k)).eval (α ^ u k) /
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
  have hpe (i : ι) : (p (Sum.inl i)).eval 0 = 1 := by
    apply E.subtype.injective
    rw [map_one, ← eval_zero_map, hp']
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
  refine nested_core hab hb hc hu hp hl hx ha1
    (P := fun i => p (.inl i)) (Q := fun i => q (.inl i))
    (V := fun i => p (.inr i)) (T := fun i => q (.inr i))
    hpe hqe hve hte σ ?_ s ?_
  · intro k hk
    apply hG k
    rw [← hgg k, hk, map_zero]
  · change y = _
    unfold y
    refine tsum_congr fun k => ?_
    change _ = E.subtype (_ * before _ _)
    rw [map_mul, before, map_prod, map_mul, map_pow, map_div₀, ← eval_map_apply,
      ← eval_map_apply, hp', hq', map_pow]
    simp only [hgg]
    rfl

/-- A non-telescoping model with quadratic multipliers. -/
theorem nested_square
    (α : ℂ) (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, α ^ u k * ∏ i ∈ Finset.range k, (1 + (α ^ u i)^2)) := by
  have h1 : ∀ (_ : Unit) n, IsAlgebraic ℚ ((1 : Polynomial ℂ).coeff n) := by
    intro _ n
    rw [coeff_one]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  have h2 : ∀ (_ : Unit) n, IsAlgebraic ℚ (((X : Polynomial ℂ)^2).coeff n) := by
    intro _ n
    rw [coeff_X_pow]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  have hG (k : ℕ) : 1 + (α ^ u k)^2 ≠ 0 := by
    intro h
    have hn' : (α ^ u k)^2 = -1 := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
    have hsmall : ‖(α ^ u k)^2‖ < 1 := by
      rw [norm_pow,norm_pow]
      exact pow_lt_one₀ (pow_nonneg (norm_nonneg _) _)
        (pow_lt_one₀ (norm_nonneg _) ha1 (hp k).ne') (by decide)
    simp [hn'] at hsmall
  simpa using nested_masks (fun _ : Unit => 1) (fun _ => 1) (fun _ => X^2) (fun _ => 1)
    h1 h1 h2 h1 (by simp) (by simp) (by simp) (by simp)
    α ha ha0 ha1 u hu hp r hr hn hl (fun _ => ()) (by simp) (by simpa using hG)

end Star
