module

public import Star.MasksWitness

/-! Finite moving masks and the variable-shift Lambert specialization. -/

@[expose] public section
open Filter Topology Polynomial
namespace SeamStar
open Seam

variable {ι : Type*} [Finite ι]
variable (P Q : ι → Polynomial ℂ)
    (hP : ∀ i n, IsAlgebraic ℚ ((P i).coeff n))
    (hQ : ∀ i n, IsAlgebraic ℚ ((Q i).coeff n))
    (hP0 : ∀ i, (P i).eval 0 = 0) (hQ0 : ∀ i, (Q i).eval 0 = 1)
    (α : ℂ) (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (σ : ℕ → ι)

include hP hQ hP0 hQ0 ha ha1 hu in
/-- Absolute convergence, independent of any witness. -/
theorem masks_summable :
    Summable (fun k => (P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k)) := by
  obtain ⟨E, _, hα, _, ⟨p, hpP⟩, ⟨q, hqQ⟩⟩ :=
    mask_field P Q hP hQ α 0 ha isAlgebraic_zero
  let x : E := ⟨α, hα⟩
  have hpz (i) : (p i).eval 0 = 0 := by
    apply E.subtype.injective
    rw [map_zero, ← eval_zero_map, hpP, hP0]
  have hqz (i) : (q i).eval 0 = 1 := by
    apply E.subtype.injective
    rw [map_one, ← eval_zero_map, hqQ, hQ0]
  obtain ⟨C,_,hC⟩ := mask_term (α := x) hpz hqz ha1
  apply Summable.of_norm_bounded
    (((summable_geometric_of_lt_one (norm_nonneg _) ha1).comp_injective hu.injective).mul_left C)
  intro k
  have h := hC (σ k) (u k)
  change ‖E.subtype ((p (σ k)).eval (x ^ u k) / (q (σ k)).eval (x ^ u k))‖ ≤ _ at h
  rw [map_div₀, ← eval_map_apply, ← eval_map_apply, hpP, hqQ, map_pow] at h
  exact h

include hP hQ hP0 hQ0 ha ha0 ha1 hu hp in
/-- General criterion. The witness tests the complete sum over a nonintegral
class after the denominators of the finite window have been cleared. -/
theorem masks_of_witness {a b : ℕ} (hab : b < a) (hb : 2 ≤ b)
    (hc : a.Coprime b)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((a:ℝ) / b)))
    (hw : MaskWitness a b α u (fun k => maskCoeff (P (σ k)) (Q (σ k)))) :
    Transcendental ℚ (∑' k, (P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k)) := by
  intro hsum
  let S := ∑' k, (P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k)
  obtain ⟨E, hE, hα, hS, ⟨p, hpP⟩, ⟨q, hqQ⟩⟩ := mask_field P Q hP hQ α S ha hsum
  let x : E := ⟨α, hα⟩
  let s : E := ⟨S, hS⟩
  have hx : x ≠ 0 := fun e => ha0 (congrArg E.subtype e)
  have hpz (i) : (p i).eval 0 = 0 := by
    apply E.subtype.injective
    rw [map_zero, ← eval_zero_map, hpP, hP0]
  have hqz (i) : (q i).eval 0 = 1 := by
    apply E.subtype.injective
    rw [map_one, ← eval_zero_map, hqQ, hQ0]
  have hr : 1 < (a : ℝ) / b := by
    rw [one_lt_div (by exact_mod_cast (show 0 < b by omega))]
    exact_mod_cast hab
  have hs : (s : ℂ) = ∑' k, E.subtype ((p (σ k)).eval (x ^ u k) / (q (σ k)).eval (x ^ u k)) := by
    change S = _
    unfold S
    apply tsum_congr
    intro i
    rw [map_div₀, ← eval_map_apply, ← eval_map_apply, hpP, hqQ, map_pow]
    rfl
  apply core_proof hab hb hc hu hp hlim hx ha1 s _ _
    (mask_bounds hpz hqz ha1 hu hp hr hlim σ s hs)
  apply maskWitness_descent
  have hco : (fun k i => (seriesCoeff (p (σ k)) (q (σ k)) i : ℂ)) =
      (fun k => maskCoeff (P (σ k)) (Q (σ k))) := by
    funext k i
    rw [← hpP, ← hqQ, maskCoeff_map]
  rw [hco]
  exact hw

include hP hQ hP0 hQ0 ha ha0 ha1 hu hp in
/-- An isolated Taylor degree need only occur infinitely often. -/
theorem masks_of_degree {a b v : ℕ} (hab : b < a) (hb : 2 ≤ b)
    (hc : a.Coprime b)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((a:ℝ) / b)))
    (ha' : ¬ a ∣ v) (hb' : ¬ b ∣ v)
    (hf : ∃ᶠ k in atTop, maskCoeff (P (σ k)) (Q (σ k)) v ≠ 0) :
    Transcendental ℚ (∑' k, (P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k)) :=
  masks_of_witness P Q hP hQ hP0 hQ0 α ha ha0 ha1 u hu hp σ hab hb hc hlim
    (maskWitness_of_degree hab hb hc ha' hb' ha0 u hf)

include hP hQ hP0 hQ0 ha ha0 ha1 hu hp in
/-- Finite families of normalized fractions with arbitrary masks.
A nonzero linear term on infinitely many selected rows is enough. -/
theorem masks_linear (_hpol : ∀ k, (Q (σ k)).eval (α ^ u k) ≠ 0)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r:ℝ)))
    (hf : ∃ᶠ k in atTop, (P (σ k)).coeff 1 ≠ 0) :
    Transcendental ℚ (∑' k, (P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k)) := by
  obtain ⟨a,b,hab,hb,hc,heq⟩ := fixed_ratio_parts r hr hn
  rw [← heq] at hlim
  apply masks_of_degree P Q hP hQ hP0 hQ0 α ha ha0 ha1 u hu hp σ
    (v := 1) hab hb hc hlim
  · intro h
    have := Nat.le_of_dvd Nat.one_pos h
    omega
  · intro h
    have := Nat.le_of_dvd Nat.one_pos h
    omega
  · exact hf.mono fun k hk => by rwa [maskCoeff_one _ (hP0 _)]

end SeamStar
