module

public import Lambert.Windows
public import Lambert.Prefix

/-! Prueba por la norma en el cuerpo generado por la suma. -/

@[expose] public section

open Filter Topology
namespace Kepler.Lambert

theorem campo_suma (S : ℝ) (hs : IsAlgebraic ℚ S) :
    ∃ E : Subfield ℝ, NumberField E ∧ S ∈ E := by
  let F := IntermediateField.adjoin ℚ ({S} : Set ℝ)
  have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hs.isIntegral
  have hF : NumberField F := {}
  exact ⟨F.toSubfield, hF, IntermediateField.mem_adjoin_simple_self ℚ S⟩

/-- Cada inmersión fija el prefijo racional de la suma. -/
theorem conjugados_cola {B : ℕ} (hB : 2 ≤ B) {E : Type} [Field E] [NumberField E]
    {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ i, 0 < u i) (s : E) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ : E →ₐ[ℚ] ℂ) (k : ℕ), ‖σ (cola B u s k)‖ ≤ C := by
  let S := ∑' i, 1 / ((B : ℝ) ^ u i - 1)
  let A (σ : E →ₐ[ℚ] ℂ) := ‖σ s‖ + S
  obtain ⟨b, hb⟩ := Finite.bddAbove_range A
  refine ⟨max 1 b, le_max_left _ _, fun σ k => ?_⟩
  have hA : A σ ≤ max 1 b := (hb (Set.mem_range_self σ)).trans (le_max_right _ _)
  have hpre : ‖σ (∑ i ∈ Finset.range k, 1 / ((B : E) ^ u i - 1))‖ ≤ S := by
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ i ∈ Finset.range k, 1 / ((B : ℝ) ^ u i - 1)) ?_
      ((series_summable hB hu hp).sum_le_tsum _ fun i _ => term_nonneg hB u hp i)
    apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : σ (1 / ((B : E) ^ u i - 1)) = ((1 / ((B : ℝ) ^ u i - 1) : ℝ) : ℂ) := by
      simp
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (term_nonneg hB u hp i)
  rw [cola, map_sub]
  exact ((norm_sub_le _ _).trans (add_le_add_right hpre _)).trans hA

/-- La ganancia cuadrática del auxiliar domina el costo de todos los conjugados. -/
theorem lambert_rational_limit {B : ℕ} (hB : 2 ≤ B)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (a b : ℕ) (hab : b < a) (hb : 2 ≤ b) (hcop : a.Coprime b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b))) :
    Transcendental ℚ (∑' k, 1 / ((B : ℝ) ^ u k - 1)) := by
  intro halg
  let S := ∑' k, 1 / ((B : ℝ) ^ u k - 1)
  obtain ⟨E, hE, hs⟩ := campo_suma S halg
  let _ : NumberField E := hE
  let s : E := ⟨S, hs⟩
  obtain ⟨d, hd, hden⟩ := denominador_fijo hB hu s
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hr : 1 < (a : ℝ) / b := by
    rw [one_lt_div hb']
    exact_mod_cast hab
  obtain ⟨A,hA,hwin⟩ := ventanas_moviles hB u hmono hu a b hab hb hcop hlim E
  obtain ⟨R₀,hR₀,hcost⟩ := costo_prefijo hB hu hr hlim d
  obtain ⟨C,_,hconj⟩ := conjugados_cola hB hmono hu s
  let R := max A (max R₀ (max C (B : ℝ)))
  have hAR : A ≤ R := le_max_left _ _
  have h₀R : R₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hCR : C ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBR : (B : ℝ) ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hR := hA.trans hAR
  have hR₁ := one_le_two.trans hR
  -- El mismo criterio de elección de grado que en norm_gap.
  let c := 10 + 14 * Module.finrank ℚ E
  have ht := (one_lt_inv₀ (t_pos hB)).mpr (t_lt_one hB)
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt R ht
  let D := p * c + 1
  have hD : 0 < D := Nat.succ_pos _
  obtain ⟨k,P,hP,hcoeff,hreal⟩ := hwin D hD
  let y := cola B u s k
  let z : E := ∑ j, P j * y ^ j.val
  let M := B ^ (4 * (D * u k)) * (d * prefixDen B u k) ^ D
  have hzreal : (z : ℝ) = ∑ j, (P j : ℝ) *
      (cola B u S k) ^ j.val := by
    change E.subtype (∑ j, P j * y ^ j.val) = _
    simp only [y, cola, map_sum, map_mul, map_pow, map_div₀, map_sub, map_one, map_natCast]
    rfl
  have hz : 0 < |(z : ℝ)| := by rw [hzreal]; exact hreal.1
  have hsmall : |(z : ℝ)| ≤ t B ^ (D ^ 2 * u k) := by rw [hzreal]; exact hreal.2
  have hM : 0 < M := Nat.mul_pos (pow_pos (by omega) _)
    (pow_pos (Nat.mul_pos hd (prefixDen_pos hB hu k)) _)
  have hi : IsIntegral ℤ ((M : E) * z) := by
    have hi' := Kepler.Fib.clear_eval (fun (_ : Fin 1) j => P j)
      (a := B ^ (4 * (D * u k))) (fun _ j => hP j)
      (isIntegral_one (R := ℤ) (B := E)) (hden k)
    simp only [Kepler.Fib.evalAux, Fin.sum_univ_one, one_pow, mul_one] at hi'
    simpa only [M, Nat.cast_mul, Nat.cast_pow] using hi'
  have hnz : z ≠ 0 := fun h => (abs_pos.mp hz) (congrArg (fun v : E => (v : ℝ)) h)
  let n := D * u k
  have hn : 0 < n := Nat.mul_pos hD (hu k)
  have hm : (M : ℝ) ≤ R ^ (10 * n) := by
    unfold M
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have hc := (hcost k D).trans (pow_le_pow_left₀ (zero_le_two.trans hR₀) h₀R n)
    have hbR := pow_le_pow_left₀ (Nat.cast_nonneg B) hBR (4 * n)
    refine (mul_le_mul hbR hc (by positivity) (pow_nonneg (zero_le_two.trans hR) _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hR₁ (by omega)
  have hσ (σ : E →ₐ[ℚ] ℂ) : ‖σ z‖ ≤ R ^ (4 * n) :=
    Kepler.Plan.cota_evaluacion (Nat.le_mul_of_pos_right D (hu k)) P y σ hR₁
      ((hconj σ k).trans hCR)
      ((hcoeff σ).trans (pow_le_pow_left₀ (zero_le_two.trans hA) hAR n))
  have hlo := Kepler.Fib.norm_split hM hi hnz (one_le_two.trans hR) n hm hσ
  have hlt : R ^ (c * n) < ((t B)⁻¹) ^ (D ^ 2 * u k) := by
    calc
      _ ≤ (((t B)⁻¹) ^ p) ^ (c * n) := pow_le_pow_left₀ (zero_le_two.trans hR) hp.le _
      _ < ((t B)⁻¹) ^ (D * n) := by
        rw [← pow_mul, ← Nat.mul_assoc]
        exact pow_lt_pow_right₀ ht (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hn)
      _ = _ := by rw [pow_two D, Nat.mul_assoc D D]
  have hl : 1 < |(z : ℝ)| * ((t B)⁻¹) ^ (D ^ 2 * u k) :=
    lt_of_le_of_lt hlo (mul_lt_mul_of_pos_left hlt hz)
  rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos (t_pos hB) _), one_mul] at hl
  exact (not_lt.mpr hsmall) hl

end Kepler.Lambert
