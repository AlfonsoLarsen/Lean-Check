module

public import V2.Slow
public import Kepler.Norm

/-!
# Enteros algebraicos con conjugados de crecimiento subexponencial

Una única cota exponencial, válida simultáneamente en todas las inmersiones
del cuerpo fijo, permite aplicar la norma en cada índice. El inverso puede
dejar de tener representantes enteros, pero conserva el crecimiento lento.
-/

@[expose] public section

open Filter
namespace Kepler.Moving
noncomputable section

/-- Subanillo de las clases con representantes enteros algebraicos
cuyos conjugados tienen crecimiento subexponencial en la escala de u. -/
def R (u : ℕ → ℕ) (hu : StrictMono u) (E : Subfield ℝ) [NumberField E] : Subring H where
  carrier := {x | ∃ v : ℕ → E, x = mk (fun k => (v k : ℝ)) ∧
    (∀ k, IsIntegral ℤ (v k)) ∧ ∀ σ : E →ₐ[ℚ] ℂ, Slow u (mk fun k => ‖σ (v k)‖)}
  zero_mem' := by
    refine ⟨fun _ => 0, rfl, fun _ => isIntegral_zero, fun σ => ?_⟩
    simp only [map_zero, norm_zero]
    exact slow_const u hu 0
  one_mem' := by
    refine ⟨fun _ => 1, rfl, fun _ => isIntegral_one, fun σ => ?_⟩
    simp only [map_one, norm_one]
    exact slow_const u hu 1
  neg_mem' := by
    rintro _ ⟨v, rfl, hi, hv⟩
    refine ⟨fun k => -v k, rfl, fun k => (hi k).neg, fun σ => ?_⟩
    simp only [map_neg, norm_neg]
    exact hv σ
  mul_mem' := by
    rintro _ _ ⟨v, rfl, hi, hv⟩ ⟨w, rfl, hj, hw⟩
    refine ⟨fun k => v k * w k, rfl, fun k => (hi k).mul (hj k), fun σ => ?_⟩
    simp only [map_mul, norm_mul]
    exact slow_mul (hv σ) (hw σ)
  add_mem' := by
    rintro _ _ ⟨v, rfl, hi, hv⟩ ⟨w, rfl, hj, hw⟩
    refine ⟨fun k => v k + w k, rfl, fun k => (hi k).add (hj k), fun σ ε hε => ?_⟩
    refine le_trans ?_ (slow_add hu (hv σ) (hw σ) ε hε)
    change ∀ᶠ k in F, |‖σ (v k + w k)‖| ≤ |‖σ (v k)‖ + ‖σ (w k)‖|
    apply Eventually.of_forall
    intro k
    rw [map_add, abs_of_nonneg (norm_nonneg _)]
    exact (norm_add_le _ _).trans (le_abs_self _)

theorem mem_R_iff {u : ℕ → ℕ} {hu : StrictMono u} {E : Subfield ℝ} [NumberField E]
    {x : H} : x ∈ R u hu E ↔ ∃ v : ℕ → E, x = mk (fun k => (v k : ℝ)) ∧
      (∀ k, IsIntegral ℤ (v k)) ∧ ∀ σ : E →ₐ[ℚ] ℂ, Slow u (mk fun k => ‖σ (v k)‖) :=
  Iff.rfl

/-- La inmersión real elegida es una de las que controla la definición. -/
theorem R_le_S (u : ℕ → ℕ) (hu : StrictMono u) (E : Subfield ℝ) [NumberField E] :
    R u hu E ≤ S u hu := by
  rintro x hx
  obtain ⟨v, rfl, _, hv⟩ := mem_R_iff.mp hx
  let ι : E →ₐ[ℚ] ℂ := (Complex.ofRealHom.comp E.subtype).toRatAlgHom
  have hι : (fun k => ‖ι (v k)‖) = (fun k => |(v k : ℝ)|) := by
    funext k
    change ‖((v k : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs]
  apply mem_iff.mpr
  intro ε hε
  have hh := hv ι ε hε
  rw [hι] at hh
  exact (le_abs_self _).trans hh

/-- La norma impide que los representantes no nulos sean
exponencialmente pequeños en la inmersión real. -/
theorem inv_mem_S {u : ℕ → ℕ} {hu : StrictMono u} {E : Subfield ℝ} [NumberField E]
    {x : H} (hx : x ∈ R u hu E) (_h : x ≠ 0) : x⁻¹ ∈ S u hu := by
  obtain ⟨v, rfl, hi, hv⟩ := mem_R_iff.mp hx
  apply mem_iff.mpr
  intro ε hε
  let d := Module.finrank ℚ E
  have hd : 0 < (d : ℝ) := by exact_mod_cast (Module.finrank_pos : 0 < d)
  let δ := ε / d
  have hδ : 0 < δ := div_pos hε hd
  have hall : ∀ᶠ k in F, ∀ σ : E →ₐ[ℚ] ℂ, ‖σ (v k)‖ ≤ Real.exp (δ * (u k : ℝ)) := by
    apply eventually_all.mpr
    intro σ
    exact (le_abs_self _).trans (hv σ δ hδ)
  change ∀ᶠ k in F, |(v k : ℝ)⁻¹| ≤ Real.exp (ε * (u k : ℝ))
  filter_upwards [hall] with k hk
  by_cases hz : v k = 0
  · simp only [hz, Subfield.coe_zero, inv_zero, abs_zero]
    exact (Real.exp_pos _).le
  have hz' : (v k : ℝ) ≠ 0 := fun h => hz (Subtype.ext h)
  rw [abs_inv, inv_le_iff_one_le_mul₀' (abs_pos.mpr hz')]
  have h1 : 1 ≤ Real.exp (δ * (u k : ℝ)) :=
    Real.one_le_exp (mul_nonneg hδ.le (Nat.cast_nonneg _))
  have hpow : Real.exp (δ * (u k : ℝ)) ^ d = Real.exp (ε * (u k : ℝ)) := by
    rw [← Real.exp_natCast_mul, ← mul_assoc, mul_div_cancel₀ _ hd.ne']
  rw [← hpow]
  exact Kepler.Fib.liouville_norm (v k) (hi k) hz h1 hk

end
end Kepler.Moving
