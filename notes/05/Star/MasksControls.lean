module

public import Star.Masks

/-! Linear masks specialize to finite algebraic perturbations of Lambert
denominators and to parity-dependent Binet quotients. -/

@[expose] public section
open Filter Topology Polynomial
namespace SeamStar
open Seam

private theorem alg_X (n : ℕ) : IsAlgebraic ℚ ((X : Polynomial ℂ).coeff n) := by
  rw [coeff_X]
  split
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

/-- Arbitrary finite-alphabet algebraic shifts and real algebraic base. -/
theorem lambert_algebraic_shifts (B : ℝ) (hB : 1 < B) (hBa : IsAlgebraic ℚ B)
    (b : ℕ → ℝ) (hb : (Set.range b).Finite) (hba : ∀ k, IsAlgebraic ℚ (b k))
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r:ℝ)))
    (hpol : ∀ k, B ^ u k + b k ≠ 0) :
    Transcendental ℚ (∑' k, 1 / (B ^ u k + b k)) := by
  let _ : Finite (Set.range b) := hb
  let σ := Set.rangeFactorization b
  let Q : Set.range b → Polynomial ℂ := fun x => 1 + C (x.val : ℂ) * X
  have hQ (x : Set.range b) (n : ℕ) : IsAlgebraic ℚ ((Q x).coeff n) := by
    have hx : IsAlgebraic ℚ (x.val : ℂ) := by
      obtain ⟨i,hi⟩ := x.property
      rw [← hi]
      exact IsAlgebraic.algebraMap (A := ℂ) (hba i)
    unfold Q
    rw [coeff_add, coeff_C_mul, coeff_one]
    apply IsAlgebraic.add _ (hx.mul (alg_X n))
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hB' (k : ℕ) : B ^ u k ≠ 0 := pow_ne_zero _ hB0.ne'
  have hs (k : ℕ) :
      (Q (σ k)).eval (((B:ℂ)⁻¹) ^ u k) = (((B ^ u k + b k) / B ^ u k : ℝ) : ℂ) := by
    have he : (σ k).val = b k := rfl
    simp only [Q, eval_add, eval_one, eval_mul, eval_C, eval_X, he, inv_pow,
      ← div_eq_mul_inv, one_add_div (pow_ne_zero (u k) (Complex.ofReal_ne_zero.mpr hB0.ne')),
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow]
  have hqx (k : ℕ) : (Q (σ k)).eval ((↑(B⁻¹) : ℂ) ^ u k) ≠ 0 := by
    rw [Complex.ofReal_inv, hs]
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero (hpol k) (hB' k))
  have h := masks_linear (fun _ => X) Q (fun _ => alg_X) hQ (by simp) (by simp [Q])
    (↑(B⁻¹) : ℂ) (IsAlgebraic.algebraMap (A := ℂ) hBa.inv)
    (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hB0).ne')
    (by rw [Complex.norm_of_nonneg (inv_pos.mpr hB0).le]; exact inv_lt_one_of_one_lt₀ hB)
    u hu hp σ hqx r hr hn hlim
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun _ => by simp))
  apply controls_real
  rw [Complex.ofReal_tsum]
  refine (show (∑' k, (↑(1 / (B ^ u k + b k)) : ℂ)) =
      ∑' k, (X : Polynomial ℂ).eval ((↑(B⁻¹) : ℂ) ^ u k) /
        (Q (σ k)).eval ((↑(B⁻¹) : ℂ) ^ u k) from ?_) ▸ ?_
  · apply tsum_congr
    intro k
    rw [eval_X, Complex.ofReal_inv, hs, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
      ← Complex.ofReal_div, inv_pow, div_div_eq_mul_div, inv_mul_cancel₀ (hB' k)]
  · exact h

theorem lambert_bounded_shifts (B : ℕ) (hB : 2 ≤ B)
    (b : ℕ → ℤ) (hb : ∃ N : ℤ, ∀ k, |b k| ≤ N)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r:ℝ)))
    (hpol : ∀ k, (B:ℝ) ^ u k + b k ≠ 0) :
    Transcendental ℚ (∑' k, 1 / ((B:ℝ) ^ u k + b k)) := by
  obtain ⟨N,hN⟩ := hb
  apply lambert_algebraic_shifts B (by exact_mod_cast (show 1 < B from hB))
    (isAlgebraic_natCast B) (fun k => b k) _ (fun k => isAlgebraic_intCast (b k))
    u hu hp r hr hn hlim hpol
  apply ((Set.finite_Icc (-N) N).image (fun n : ℤ => (n:ℝ))).subset
  rintro _ ⟨k,rfl⟩
  exact ⟨b k, abs_le.mp (hN k), rfl⟩

theorem lambert_three_shifts
    (b : ℕ → ℤ) (hb : ∀ k, b k = 1 ∨ b k = 2 ∨ b k = 3)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r:ℝ))) :
    Transcendental ℚ (∑' k, 1 / ((2:ℝ) ^ u k + b k)) := by
  have hbd : ∃ N : ℤ, ∀ k, |b k| ≤ N := by
    refine ⟨3, fun k => ?_⟩
    have := hb k
    rw [abs_le]
    omega
  have hpos (k : ℕ) : 0 < b k := by have := hb k; omega
  have hpol (k : ℕ) : ((2:ℕ):ℝ) ^ u k + b k ≠ 0 :=
    (add_pos (pow_pos (by norm_num) _) (Int.cast_pos.mpr (hpos k))).ne'
  simpa only [Nat.cast_ofNat] using
    lambert_bounded_shifts 2 (by decide) b hbd u hu hp r hr hn hlim hpol


/-- This proof specializes the finite-mask theorem rather than invoking the
sign theorem or any earlier transcendence result. -/
theorem masks_binary_signs : SignStatement := by
  intro α ha ha0 ha1 u hu hp r hr hn hlim s hs
  have hf : (Set.range s).Finite := by
    apply ((Set.finite_singleton (-1 : ℂ)).insert 1).subset
    rintro _ ⟨k,rfl⟩
    exact hs k
  let _ : Finite (Set.range s) := hf
  let σ := Set.rangeFactorization s
  let Q : Set.range s → Polynomial ℂ := fun x => 1 - C x.val * X ^ 2
  have hQ (x : Set.range s) (n : ℕ) : IsAlgebraic ℚ ((Q x).coeff n) := by
    have hx : IsAlgebraic ℚ x.val := by
      obtain ⟨i,hi⟩ := x.property
      rw [← hi]
      rcases hs i with h|h
      · rw [h]
        exact isAlgebraic_one
      · rw [h]
        exact isAlgebraic_one.neg
    unfold Q
    rw [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_one]
    apply IsAlgebraic.sub
    · split
      · exact isAlgebraic_one
      · exact isAlgebraic_zero
    · apply hx.mul
      split
      · exact isAlgebraic_one
      · exact isAlgebraic_zero
  have he (k) : (σ k).val = s k := rfl
  have hqx (k : ℕ) : (Q (σ k)).eval (α ^ u k) ≠ 0 := by
    simp only [Q, he, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one, sub_ne_zero]
    have hs' : ‖s k‖ = 1 := by rcases hs k with h|h <;> simp [h]
    have ht : ‖s k * (α ^ u k)^2‖ < 1 := by
      rw [norm_mul, hs', one_mul, norm_pow, norm_pow]
      exact pow_lt_one₀ (by positivity)
        (pow_lt_one₀ (norm_nonneg _) ha1 (hp k).ne') (by decide)
    intro e
    rw [← e, norm_one] at ht
    exact (lt_irrefl _ ht)
  have h := masks_linear (fun _ => X) Q (fun _ => alg_X) hQ (by simp) (by simp [Q])
    α ha ha0 ha1 u hu hp σ hqx r hr hn hlim
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun _ => by simp))
  simpa only [Q, he, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one] using h

theorem masks_fibonacci
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / (Nat.fib (u k) : ℝ)) :=
  controls_binary masks_binary_signs fibonacci_law u hmono hu r hr hn hlim

theorem masks_pell
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / (pell (u k) : ℝ)) :=
  controls_binary masks_binary_signs pell_law u hmono hu r hr hn hlim

theorem masks_lucas
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / (lucas (u k) : ℝ)) :=
  controls_binary masks_binary_signs lucas_law u hmono hu r hr hn hlim

end SeamStar
