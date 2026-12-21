module

public import Star.Nested
public import Star.Masks

/-! Ratios of two sums with the same running product. A single scalar
determinant checks that the leading term survives the passage to the quotient. -/

@[expose] public section
open Filter Topology Polynomial SeamStar
namespace Star
noncomputable section

variable {ι : Type*}

def nested_term (P Q V T : ι → Polynomial ℂ) (α : ℂ) (u : ℕ → ℕ) (σ : ℕ → ι)
    (k : ℕ) : ℂ :=
  α ^ u k * ((P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k)) *
    ∏ i ∈ Finset.range k, (1 + (V (σ i)).eval (α ^ u i) / (T (σ i)).eval (α ^ u i))

def nested_value (P Q V T : ι → Polynomial ℂ) (α : ℂ) (u : ℕ → ℕ) (σ : ℕ → ι) : ℂ :=
  ∑' k, nested_term P Q V T α u σ k

variable [Finite ι]

/-- Independent convergence, even if a multiplier vanishes or P has zero constant term. -/
theorem nested_summable (P Q V T : ι → Polynomial ℂ)
    (hP : ∀ i n, IsAlgebraic ℚ ((P i).coeff n))
    (hQ : ∀ i n, IsAlgebraic ℚ ((Q i).coeff n))
    (hV : ∀ i n, IsAlgebraic ℚ ((V i).coeff n))
    (hT : ∀ i n, IsAlgebraic ℚ ((T i).coeff n))
    (hQ0 : ∀ i, (Q i).eval 0 = 1)
    (hV0 : ∀ i, (V i).eval 0 = 0) (hT0 : ∀ i, (T i).eval 0 = 1)
    (α : ℂ) (ha : IsAlgebraic ℚ α) (ha1 : ‖α‖ < 1)
    (u : ℕ → ℕ) (hu : StrictMono u) (σ : ℕ → ι) :
    Summable (nested_term P Q V T α u σ) := by
  have h := masks_summable V T hV hT hV0 hT0 α ha ha1 u hu σ
  obtain ⟨B,hB⟩ := (multipliable_one_add_of_summable
    h.norm).hasProd.tendsto_prod_nat.norm.bddAbove_range
  have hXP (i : ι) (n : ℕ) : IsAlgebraic ℚ ((X * P i).coeff n) := by
    cases n with
    | zero => rw [coeff_X_mul_zero]; exact isAlgebraic_zero
    | succ n => rw [coeff_X_mul]; exact hP i n
  have hz := masks_summable (fun i => X * P i) Q hXP hQ
    (by intro i; simp) hQ0 α ha ha1 u hu σ
  apply Summable.of_norm_bounded (hz.norm.mul_right B)
  intro k
  rw [nested_term,norm_mul, eval_mul, eval_X, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hB (Set.mem_range_self k)) (norm_nonneg _)

/-- If the two leading constants are A and B, an algebraic quotient s
would annihilate the complete series with linear coefficient A - s B. -/
theorem nested_quotient (P W Q V T : ι → Polynomial ℂ)
    (hP : ∀ i n, IsAlgebraic ℚ ((P i).coeff n))
    (hW : ∀ i n, IsAlgebraic ℚ ((W i).coeff n))
    (hQ : ∀ i n, IsAlgebraic ℚ ((Q i).coeff n))
    (hV : ∀ i n, IsAlgebraic ℚ ((V i).coeff n))
    (hT : ∀ i n, IsAlgebraic ℚ ((T i).coeff n))
    {A B : ℂ} (hP0 : ∀ i, (P i).eval 0 = A) (hW0 : ∀ i, (W i).eval 0 = B)
    (hQ0 : ∀ i, (Q i).eval 0 = 1)
    (hV0 : ∀ i, (V i).eval 0 = 0) (hT0 : ∀ i, (T i).eval 0 = 1)
    (α : ℂ) (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ)))
    (σ : ℕ → ι)
    (hpol : ∀ k, (Q (σ k)).eval (α ^ u k) ≠ 0 ∧ (T (σ k)).eval (α ^ u k) ≠ 0)
    (hG : ∀ k, 1 + (V (σ k)).eval (α ^ u k) / (T (σ k)).eval (α ^ u k) ≠ 0)
    (hy : nested_value W Q V T α u σ ≠ 0)
    (hdet : A * nested_value W Q V T α u σ ≠ B * nested_value P Q V T α u σ) :
    Transcendental ℚ (nested_value P Q V T α u σ / nested_value W Q V T α u σ) := by
  let x := nested_value P Q V T α u σ
  let y := nested_value W Q V T α u σ
  let s := x / y
  let d := A - s * B
  have heq : s * y = x := div_mul_cancel₀ _ hy
  have hd : d ≠ 0 := by
    intro h
    have hA : A = s * B := sub_eq_zero.mp h
    apply hdet
    change A * y = B * x
    rw [hA, ← heq]
    ring
  intro h
  have hs : IsAlgebraic ℚ s := h
  have hA : IsAlgebraic ℚ A := by
    rw [← hP0 (σ 0), ← coeff_zero_eq_eval_zero]; exact hP _ _
  have hB : IsAlgebraic ℚ B := by
    rw [← hW0 (σ 0), ← coeff_zero_eq_eval_zero]; exact hW _ _
  have hda : IsAlgebraic ℚ d := hA.sub (hs.mul hB)
  let M := fun i => C d⁻¹ * (P i - C s * W i)
  have hM (i : ι) (n : ℕ) : IsAlgebraic ℚ ((M i).coeff n) := by
    rw [show M i = _ from rfl, coeff_C_mul, coeff_sub, coeff_C_mul]
    exact hda.inv.mul ((hP i n).sub (hs.mul (hW i n)))
  have hM0 (i : ι) : (M i).eval 0 = 1 := by
    simp only [M,eval_mul,eval_sub,eval_C,hP0,hW0]
    exact inv_mul_cancel₀ hd
  have ht : Transcendental ℚ (nested_value M Q V T α u σ) :=
    nested_masks M Q V T hM hQ hV hT hM0 hQ0 hV0 hT0 α ha ha0 ha1 u hu hp r hr hn hl σ hpol hG
  have hx := nested_summable P Q V T hP hQ hV hT hQ0 hV0 hT0 α ha ha1 u hu σ
  have hw := nested_summable W Q V T hW hQ hV hT hQ0 hV0 hT0 α ha ha1 u hu σ
  have hz : nested_value M Q V T α u σ = 0 := by
    have hterm (k : ℕ) : nested_term M Q V T α u σ k =
        d⁻¹ * (nested_term P Q V T α u σ k - s * nested_term W Q V T α u σ k) := by
      simp only [nested_term,M,eval_mul,eval_sub,eval_C,div_eq_mul_inv]
      ring
    unfold nested_value
    simp_rw [hterm]
    rw [tsum_mul_left, hx.tsum_sub (hw.mul_left s), tsum_mul_left]
    change d⁻¹ * (x - s * y) = 0
    rw [heq, sub_self, mul_zero]
  exact ht (hz.symm ▸ isAlgebraic_zero)

end
end Star
