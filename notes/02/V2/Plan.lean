module

public import Kepler.Field
public import Kepler.NormBudget

/-!
# Reducción por la norma y enunciado de las ventanas móviles

Se mantiene la proposición del plano de trabajo original. En esta versión
`Kepler.Moving.ventanas_moviles` proporciona su demostración y
`Kepler.Moving.fibonacci_noninteger_ratio` enuncia la conclusión general.
El argumento por la norma de este módulo se usa sin cambiar sus hipótesis.
-/

@[expose] public section

open Filter Topology Kepler.Fib

namespace Kepler.Plan

/-- Cola de la sucesión u después de retirar sus primeros k términos,
normalizada por w, que en la aplicación es la raíz cuadrada de cinco. -/
noncomputable def cola {E : Type} [Field E] (u : ℕ → ℕ) (s w : E) (k : ℕ) : E :=
  (s - ∑ i ∈ Finset.range k, 1 / (Nat.fib (u i) : E)) / w

/-- Un mismo d sirve para todas las ventanas, incluso antes de elegir el grado D. -/
theorem denominador_fijo {E : Type} [Field E] [NumberField E]
    {u : ℕ → ℕ} (hu : ∀ i, 0 < u i) (s w : E) :
    ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ,
      IsIntegral ℤ (((d * prefixDen u k : ℕ) : E) * cola u s w k) := by
  obtain ⟨d, hd, h⟩ := clear_finite (fun i : Bool => if i then s / w else w⁻¹)
  have hs : IsIntegral ℤ ((d : E) * (s / w)) := h true
  have hw : IsIntegral ℤ ((d : E) * w⁻¹) := h false
  refine ⟨d, hd, fun k => ?_⟩
  have heq : (((d * prefixDen u k : ℕ) : E) * cola u s w k) =
      ((d : E) * (s / w)) * (prefixDen u k : E) -
      ((d : E) * w⁻¹) * (prefixNum u k : E) := by
    rw [← prefixDen_clear (K := E) hu k, Nat.cast_mul, cola]
    simp only [div_eq_mul_inv]
    ring
  rw [heq]
  exact (hs.mul (isIntegral_natCast _)).sub (hw.mul (isIntegral_natCast _))

/-- La masa de los índices anteriores está acotada por un múltiplo fijo
del índice actual, también cuando el crecimiento geométrico es solo asintótico. -/
theorem masa_prefijo {u : ℕ → ℕ} (hu : ∀ i, 0 < u i) {r : ℝ} (hr : 1 < r)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 r)) :
    ∃ C : ℕ, ∀ k : ℕ, (∑ i ∈ Finset.range k, u i) ≤ C * u k := by
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds hsr))
  obtain ⟨c,hc⟩ := exists_nat_gt (1 / (s - 1))
  let C := c + ∑ i ∈ Finset.range k₀, u i
  have hC : 1 ≤ (C : ℝ) * (s - 1) := by
    apply (div_le_iff₀ (sub_pos.mpr hs)).mp
    exact hc.le.trans (by exact_mod_cast (show c ≤ C by unfold C; omega))
  have init (k : ℕ) (hk : k ≤ k₀) : (∑ i ∈ Finset.range k, u i) ≤ C * u k := by
    have he : (∑ i ∈ Finset.range k, u i) ≤ ∑ i ∈ Finset.range k₀, u i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hk)
    exact he.trans ((Nat.le_add_left _ c).trans (Nat.le_mul_of_pos_right C (hu k)))
  refine ⟨C, fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < k₀
    · exact init _ hk
    have hpos : (0:ℝ) < u k := by exact_mod_cast hu k
    have hstep := (lt_div_iff₀ hpos).mp (hk₀ k (le_of_not_gt hk))
    have he : (C : ℝ) * u k + u k ≤ C * (u (k + 1) : ℝ) := by
      have hj := mul_le_mul_of_nonneg_right hC hpos.le
      have hl := mul_le_mul_of_nonneg_left hstep.le (Nat.cast_nonneg (α := ℝ) C)
      nlinarith only [hj,hl]
    rw [Finset.sum_range_succ]
    exact (Nat.add_le_add_right ih _).trans (by exact_mod_cast he)

theorem costo_prefijo {u : ℕ → ℕ} (hu : ∀ i, 0 < u i) {r : ℝ} (hr : 1 < r)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 r)) (d : ℕ) :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ k D : ℕ,
      ((d * prefixDen u k : ℕ) : ℝ) ^ D ≤ R ^ (D * u k) := by
  obtain ⟨C,hC⟩ := masa_prefijo hu hr hlim
  let R := max 2 (d : ℝ) * 2 ^ C
  have hR : 2 ≤ R := (le_max_left (2 : ℝ) (d : ℝ)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two))
  refine ⟨R,hR,fun k D => ?_⟩
  have hd : (d : ℝ) ≤ max 2 (d : ℝ) ^ (u k) := by
    exact (le_max_right _ _).trans
      (le_self_pow₀ (one_le_two.trans (le_max_left _ _)) (hu k).ne')
  have hp : (prefixDen u k : ℝ) ≤ ((2:ℝ) ^ C) ^ (u k) := by
    rw [← pow_mul]
    exact_mod_cast (prefixDen_le u k).trans (Nat.pow_le_pow_right (by decide) (hC k))
  rw [Nat.mul_comm D, pow_mul, Nat.cast_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [show R = max 2 (d : ℝ) * 2 ^ C by rfl, mul_pow]
  exact mul_le_mul hd hp (by positivity) (by positivity)

/-- Los conjugados de la cola están uniformemente acotados. -/
theorem conjugados_cola {E : Type} [Field E] [NumberField E]
    {u : ℕ → ℕ} (hu : StrictMono u) (s w : E) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ : E →ₐ[ℚ] ℂ) (k : ℕ), ‖σ (cola u s w k)‖ ≤ C := by
  let S := ∑' i, 1 / (Nat.fib (u i) : ℝ)
  let B (σ : E →ₐ[ℚ] ℂ) := (‖σ s‖ + S) * ‖σ (w⁻¹)‖
  obtain ⟨b, hb⟩ := Finite.bddAbove_range B
  refine ⟨max 1 b, le_max_left _ _, fun σ k => ?_⟩
  have hB : B σ ≤ max 1 b := (hb (Set.mem_range_self σ)).trans (le_max_right _ _)
  have hp : ‖σ (∑ i ∈ Finset.range k, 1 / (Nat.fib (u i) : E))‖ ≤ S := by
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    simp only [map_div₀, map_natCast, map_one, norm_div, norm_one, Complex.norm_natCast]
    exact (series_summable hu).sum_le_tsum _ (fun i _ => by positivity)
  rw [cola, div_eq_mul_inv, map_mul, norm_mul, map_sub]
  exact (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add_right hp _))
    (norm_nonneg _)).trans hB

/-- Después de evaluar la primera variable del auxiliar en un entero algebraico,
solo se necesita un polinomio en la cola. -/
theorem cota_evaluacion {E : Type} [Field E] [NumberField E]
    {D n : ℕ} (hn : D ≤ n) (P : Fin (D + 1) → E) (y : E) (σ : E →ₐ[ℚ] ℂ)
    {R : ℝ} (hR : 1 ≤ R) (hy : ‖σ y‖ ≤ R) (hp : ∑ j, ‖σ (P j)‖ ≤ R ^ n) :
    ‖σ (∑ j, P j * y ^ j.val)‖ ≤ R ^ (4 * n) := by
  rw [map_sum]
  calc
    _ ≤ ∑ j, ‖σ (P j)‖ * R ^ n := by
      apply norm_sum_le_of_le
      intro j _
      rw [map_mul, map_pow, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg _) hy _).trans
          (pow_le_pow_right₀ hR (j.is_le.trans hn))) (norm_nonneg _)
    _ ≤ R ^ n * R ^ n := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hp (pow_nonneg (zero_le_one.trans hR) _)
    _ ≤ _ := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hR (by omega)

/-- Condición probada en V2.Main. No se presupone que la suma pertenezca al cuerpo E.
Los coeficientes en la variable de la cola incluyen la evaluación de X.
La constante A se elige antes del grado y de la ventana. -/
def VentanasMoviles : Prop :=
  ∀ (u : ℕ → ℕ), StrictMono u → (∀ i, 0 < u i) →
  ∀ a b : ℕ, b < a → 2 ≤ b → a.Coprime b →
  Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)) →
  ∀ (E : Subfield ℝ) [NumberField E], t ∈ E →
  ∃ A : ℝ, 2 ≤ A ∧ ∀ D : ℕ, 0 < D →
  ∃ (k : ℕ) (P : Fin (D + 1) → E),
    (∀ j, IsIntegral ℤ (P j)) ∧
    (∀ σ : E →ₐ[ℚ] ℂ, ∑ j, ‖σ (P j)‖ ≤ A ^ (D * u k)) ∧
    let y := cola u (∑' i, 1 / (Nat.fib (u i) : ℝ)) (Real.sqrt 5) k
    let z := ∑ j, (P j : ℝ) * y ^ j.val
    0 < |z| ∧ |z| ≤ t ^ (D ^ 2 * u k)

/-- Reducción condicional del caso racional no entero por la norma del cuerpo. -/
theorem trascendencia_condicional (ventanas : VentanasMoviles)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (a b : ℕ) (hab : b < a) (hb : 2 ≤ b) (hcop : a.Coprime b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b))) :
    Transcendental ℚ (∑' k, 1 / (Nat.fib (u k) : ℝ)) := by
  intro halg
  let S := ∑' k, 1 / (Nat.fib (u k) : ℝ)
  obtain ⟨E, hE, hs, hw, htE⟩ := field_of_sum S halg
  let _ : NumberField E := hE
  let s : E := ⟨S, hs⟩
  let w : E := ⟨Real.sqrt 5, hw⟩
  obtain ⟨d, hd, hden⟩ := denominador_fijo hu s w
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hr : 1 < (a : ℝ) / b := by
    rw [one_lt_div hb']
    exact_mod_cast hab
  obtain ⟨A,hA,hwin⟩ := ventanas u hmono hu a b hab hb hcop hlim E htE
  obtain ⟨B,hB,hcost⟩ := costo_prefijo hu hr hlim d
  obtain ⟨C,_,hconj⟩ := conjugados_cola hmono s w
  let R := max A (max B C)
  have hAR : A ≤ R := le_max_left _ _
  have hBR : B ≤ R := (le_max_left _ C).trans (le_max_right _ _)
  have hCR : C ≤ R := (le_max_right B _).trans (le_max_right _ _)
  have hR := hA.trans hAR
  have hR₁ := one_le_two.trans hR
  -- El mismo criterio de elección de grado que en norm_gap.
  let c := 10 + 14 * Module.finrank ℚ E
  have ht := (one_lt_inv₀ t_pos).mpr t_lt_one
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt R ht
  let D := p * c + 1
  have hD : 0 < D := Nat.succ_pos _
  obtain ⟨k,P,hP,hcoeff,hreal⟩ := hwin D hD
  let y := cola u s w k
  let z : E := ∑ j, P j * y ^ j.val
  let M := (d * prefixDen u k) ^ D
  have hzreal : (z : ℝ) = ∑ j, (P j : ℝ) *
      (cola u S (Real.sqrt 5) k) ^ j.val := by
    change E.subtype (∑ j, P j * y ^ j.val) = _
    simp only [y, cola, map_sum, map_mul, map_pow, map_div₀, map_sub, map_one, map_natCast]
    rfl
  have hz : 0 < |(z : ℝ)| := by rw [hzreal]; exact hreal.1
  have hsmall : |(z : ℝ)| ≤ t ^ (D ^ 2 * u k) := by rw [hzreal]; exact hreal.2
  have hM : 0 < M := pow_pos (Nat.mul_pos hd (prefixDen_pos hu k)) _
  have hi : IsIntegral ℤ ((M : E) * z) := by
    have hi' := clear_eval (fun (_ : Fin 1) j => P j)
      (a := 1) (fun _ j => by simpa using hP j)
      (isIntegral_one (R := ℤ) (B := E)) (hden k)
    simp only [evalAux, Fin.sum_univ_one, one_pow, mul_one, Nat.cast_one, one_mul] at hi'
    unfold M
    rw [Nat.cast_pow]
    exact hi'
  have hnz : z ≠ 0 := fun h => (abs_pos.mp hz) (congrArg (fun v : E => (v : ℝ)) h)
  let n := D * u k
  have hn : 0 < n := Nat.mul_pos hD (hu k)
  have hm : (M : ℝ) ≤ R ^ (10 * n) := by
    unfold M
    rw [Nat.cast_pow]
    exact (hcost k D).trans ((pow_le_pow_left₀ (zero_le_two.trans hB) hBR n).trans
      (pow_le_pow_right₀ hR₁ (by omega)))
  have hσ (σ : E →ₐ[ℚ] ℂ) : ‖σ z‖ ≤ R ^ (4 * n) :=
    cota_evaluacion (Nat.le_mul_of_pos_right D (hu k)) P y σ hR₁
      ((hconj σ k).trans hCR)
      ((hcoeff σ).trans (pow_le_pow_left₀ (zero_le_two.trans hA) hAR n))
  have hlo := norm_split hM hi hnz (one_le_two.trans hR) n hm hσ
  have hlt : R ^ (c * n) < (t⁻¹) ^ (D ^ 2 * u k) := by
    calc
      _ ≤ ((t⁻¹) ^ p) ^ (c * n) := pow_le_pow_left₀ (zero_le_two.trans hR) hp.le _
      _ < (t⁻¹) ^ (D * n) := by
        rw [← pow_mul, ← Nat.mul_assoc]
        exact pow_lt_pow_right₀ ht (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hn)
      _ = _ := by rw [pow_two D, Nat.mul_assoc D D]
  have hl : 1 < |(z : ℝ)| * (t⁻¹) ^ (D ^ 2 * u k) :=
    lt_of_le_of_lt hlo (mul_lt_mul_of_pos_left hlt hz)
  rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos t_pos _), one_mul] at hl
  exact (not_lt.mpr hsmall) hl

end Kepler.Plan
