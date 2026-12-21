module

public import Kepler.TailClear
public import Kepler.Norm
public import Kepler.PowerBudget
public import Kepler.EvalBound

/-!
# Separación en un cuerpo fijo

Fijamos R y d antes de elegir D y la longitud de la ventana.
El denominador de P es fijo después de elegir P. El factor variable del
prefijo se controla por separado. En esta ruta no se usan alturas.
-/

@[expose] public section

open Filter
namespace Kepler.Fib
noncomputable section

/-- Separación para un valor z al que un multiplicador natural vuelve entero.
Las cotas de los conjugados de z se dan antes de aplicar el multiplicador. -/
theorem norm_split {K : Subfield ℝ} [NumberField K] {z : K} {M : ℕ}
    (hM : 0 < M) (hi : IsIntegral ℤ ((M : K) * z)) (hz : z ≠ 0)
    {R : ℝ} (hR : 1 ≤ R) (n : ℕ)
    (hm : (M : ℝ) ≤ R ^ (10 * n))
    (hc : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ z‖ ≤ R ^ (4 * n)) :
    1 ≤ |(z : ℝ)| * R^((10 + 14 * Module.finrank ℚ K)*n) := by
  have hx : (M : K) * z ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne') hz
  have hs (σ : K →ₐ[ℚ] ℂ) : ‖σ ((M : K) * z)‖ ≤ R^(14*n) := by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast,
      show 14*n = 10*n + 4*n by omega, pow_add]
    exact mul_le_mul hm (hc σ) (norm_nonneg _) (zero_le_one.trans (one_le_pow₀ hR))
  have hh := liouville_norm ((M : K) * z) hi hx (one_le_pow₀ hR) hs
  have hcast : (((M : K) * z : K) : ℝ) = (M : ℝ) * (z : ℝ) := by
    change K.subtype ((M : K) * z) = _
    rw [map_mul, map_natCast]
    rfl
  rw [hcast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hh
  refine hh.trans ?_
  calc
    _ ≤ R ^ (10*n) * |(z : ℝ)| * (R ^ (14*n)) ^ Module.finrank ℚ K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (abs_nonneg _))
        (zero_le_one.trans (one_le_pow₀ (one_le_pow₀ hR)))
    _ = _ := by
      rw [mul_comm _ |(z : ℝ)|, mul_assoc, ← pow_mul, ← pow_add]
      congr 2
      ring

/-- Tras multiplicar el auxiliar por la potencia del denominador del prefijo,
un único entero q * d^D sirve para todos los índices de la sucesión. -/
theorem fixed_denominator {K : Subfield ℝ} [NumberField K] (s w a : K) (ha : (a : ℝ) = t)
    {d : ℕ} (hd : ∀ k : ℕ, IsIntegral ℤ (((d * prefixDen idx k : ℕ) : K) * tailK s w k))
    {D m : ℕ} (P : Fin m → Fin (D+1) → K) :
    ∃ q : ℕ, 0 < q ∧ ∀ k r : ℕ,
      IsIntegral ℤ (((q * d^D : ℕ) : K) *
        ((prefixDen idx k : K)^D * evalAux P (a^r) (tailK s w k))) := by
  obtain ⟨q,hq,hqP⟩ := clear_finite (fun ij : Fin m × Fin (D+1) => P ij.1 ij.2)
  refine ⟨q,hq,fun k r => ?_⟩
  have hi := clear_eval P (fun i j => hqP (i,j)) ((t_integral a ha).pow r) (hd k)
  simp only [Nat.cast_mul, Nat.cast_pow, mul_pow, mul_assoc] at hi ⊢
  exact hi

/-- The exponent budget is linear in D, uniformly in the chosen polynomial
and window length. The threshold in k is allowed to depend on both. -/
theorem norm_budget {K : Subfield ℝ} [NumberField K] (s w a : K) (ha : (a : ℝ) = t) :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ D : ℕ, 0 < D → ∀ L : ℕ,
      ∀ P : Fin (D*2^L) → Fin (D+1) → K, ∀ᶠ k in atTop,
      let z := evalAux P (a ^ (2 * step L k)) (tailK s w k)
      z ≠ 0 → 1 ≤ |(z : ℝ)| *
        R^((10 + 14 * Module.finrank ℚ K) * (D * 2^L * step L k)) := by
  obtain ⟨d, hd, hden⟩ := tail_clear s w
  obtain ⟨C, _, hC⟩ := tail_conjugates s w a
  let R := max (max 2 (d : ℝ)) C
  have hR : 2 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hdr : (d : ℝ) ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hcr : C ≤ R := le_max_right _ _
  have hR1 : 1 < R := one_lt_two.trans_le hR
  refine ⟨R,hR,?_⟩
  intro D hD L P
  obtain ⟨q,hq,hfixed⟩ := fixed_denominator s w a ha hden P
  obtain ⟨A,_,hA⟩ := eval_conjugates P
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (max (q : ℝ) A) hR1
  filter_upwards [tendsto_atTop.mp (step_tendsto L) (b+1)] with k hk
  have hm : 0 < step L k := by omega
  have hbig := hb.le.trans (pow_le_pow_right₀ hR1.le (show b ≤ step L k by omega))
  let d' := d * prefixDen idx k
  have hd' : 0 < d' := Nat.mul_pos hd (prefixDen_pos
    (fun j => Nat.lt_of_lt_of_le (by decide) (idx_ge_two j)) k)
  let M := q * d'^D
  have hM : 0 < M := Nat.mul_pos hq (pow_pos hd' _)
  let x := a ^ (2 * step L k)
  let y := tailK s w k
  let z := evalAux P x y
  have hi : IsIntegral ℤ ((M : K) * z) := by
    have hi' := hfixed k (2 * step L k)
    simp only [M, d', z, x, y, Nat.cast_mul, Nat.cast_pow, mul_pow, mul_assoc] at hi' ⊢
    exact hi'
  have hcost : (M : ℝ) ≤ R^(10 * (D * 2^L * step L k)) := by
    rw [show M = q * d'^D by rfl, Nat.cast_mul, Nat.cast_pow]
    exact denom_power hR hdr ((le_max_left _ _).trans hbig) hD hm
  have hσ (σ : K →ₐ[ℚ] ℂ) : ‖σ z‖ ≤ R^(4 * (D * 2^L * step L k)) := by
    have hx : ‖σ x‖ ≤ R ^ (2 * step L k) := by
      unfold x
      rw [map_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hC σ k).2.trans hcr) _
    exact (hA σ x y _ _ (one_le_pow₀ hR1.le) hR1.le hx ((hC σ k).1.trans hcr)).trans
      (eval_power hR ((le_max_right _ _).trans hbig) hD hm)
  exact fun hz => norm_split hM hi hz hR1.le _ hcost hσ

/-- Select the degree before the window, so quadratic vanishing beats the
linear cost of the field norm for all sufficiently large indices. -/
theorem norm_gap {K : Subfield ℝ} [NumberField K] (s w a : K) (ha : (a : ℝ) = t) :
    ∃ D : ℕ, 0 < D ∧ ∀ L : ℕ, ∀ P : Fin (D*2^L) → Fin (D+1) → K,
      ∀ᶠ k in atTop, let z := evalAux P (a ^ (2 * step L k)) (tailK s w k)
      z ≠ 0 → (t ^ step L k) ^ (D^2*2^L) < |(z : ℝ)| := by
  obtain ⟨R,hR,hbudget⟩ := norm_budget s w a ha
  let c := 10 + 14 * Module.finrank ℚ K
  have ht := (one_lt_inv₀ t_pos).mpr t_lt_one
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt R ht
  let D := p * c + 1
  have hD : 0 < D := Nat.succ_pos _
  refine ⟨D,hD,?_⟩
  intro L P
  filter_upwards [hbudget D hD L P, tendsto_atTop.mp (step_tendsto L) 1] with k h hk
  let n := D * 2^L * step L k
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos hD (Nat.two_pow_pos L)) hk
  have hlt : R^(c*n) < (t⁻¹)^(step L k * (D^2*2^L)) := by
    calc
      _ ≤ ((t⁻¹)^p)^(c*n) :=
        pow_le_pow_left₀ (zero_le_two.trans hR) hp.le _
      _ < (t⁻¹)^(D*n) := by
        rw [← pow_mul, ← Nat.mul_assoc]
        exact pow_lt_pow_right₀ ht (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hn)
      _ = _ := by unfold n; congr 1; ring
  let z := evalAux P (a ^ (2 * step L k)) (tailK s w k)
  intro _ hz
  have hpos : 0 < |(z : ℝ)| := abs_pos.mpr (fun he => hz (Subtype.ext he))
  have hl : 1 < |(z : ℝ)| * (t⁻¹)^(step L k * (D^2*2^L)) :=
    lt_of_le_of_lt (h hz) (mul_lt_mul_of_pos_left hlt hpos)
  rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos t_pos _), one_mul, pow_mul] at hl
  exact hl

end
end Kepler.Fib
