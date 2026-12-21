module

public import V2.Base
public import V2.Integral

/-! # Desfases sublineales en ventanas de longitud fija -/

@[expose] public section

open Filter Topology Kepler.Fib
namespace Kepler.Moving

/-- Un número fijo de pasos multiplica los cocientes límite. -/
theorem ratio_steps {u : ℕ → ℕ} (hpos : ∀ k, 0 < u k) {r : ℝ}
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 r)) (j : ℕ) :
    Tendsto (fun k => (u (k + j) : ℝ) / u k) atTop (𝓝 (r ^ j)) := by
  induction j with
  | zero =>
    have hn (k : ℕ) : (u k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos k).ne'
    simp only [Nat.add_zero, div_self (hn _), pow_zero]
    exact tendsto_const_nhds
  | succ j ih =>
    rw [pow_succ']
    refine ((hlim.comp (tendsto_add_atTop_nat j)).mul ih).congr' (Eventually.of_forall fun k => ?_)
    have hn : (u (k + j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos _).ne'
    simp only [Function.comp_apply, ← Nat.add_assoc, div_mul_div_cancel₀ hn]

theorem quotient_ratio {u : ℕ → ℕ} (hu : StrictMono u) (hpos : ∀ i, 0 < u i)
    {d : ℕ} (hd : 0 < d) :
    Tendsto (fun k => ((u k / d : ℕ) : ℝ) / u k) atTop (𝓝 (1 / (d : ℝ))) := by
  have ht : Tendsto (fun k => (u k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop
  have hmod : Tendsto (fun k => ((u k % d : ℕ) : ℝ) / u k) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x := (d : ℝ))).div_atTop ht)
      (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun k => div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt _ hd).le)
        (Nat.cast_nonneg _))
  have h := (hmod.const_sub 1).div_const (d : ℝ)
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  have hm : ((u k % d : ℕ) : ℝ) + d * ((u k / d : ℕ) : ℝ) = u k := by
    exact_mod_cast Nat.mod_add_div (u k) d
  have hn : (u k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos _).ne'
  dsimp only
  rw [div_eq_iff (Nat.cast_ne_zero.mpr hd.ne'), sub_eq_iff_eq_add', div_mul_eq_mul_div,
    mul_comm _ (d : ℝ), ← add_div, hm, div_self hn]

/-- La diferencia entre el exponente verdadero y el exponente modelado,
dividida por el índice de referencia, tiende a cero. -/
theorem offset_limit {u : ℕ → ℕ} (hu : StrictMono u) (hpos : ∀ i, 0 < u i)
    {a b : ℕ} (hb : 2 ≤ b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)))
    {L j : ℕ} (hj : j ≤ L + 1) :
    Tendsto (fun k => ((u (k + j) : ℝ) -
      ((a ^ j * b ^ (L + 1 - j) * (u k / b ^ (L + 1)) : ℕ) : ℝ)) / u k) atTop (𝓝 0) := by
  have hb' : 0 < b := by omega
  have hpow : (b : ℝ) ^ (L + 1) = (b : ℝ) ^ j * (b : ℝ) ^ (L + 1 - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  have hw : ((a ^ j * b ^ (L + 1 - j) : ℕ) : ℝ) * (1 / ((b ^ (L + 1) : ℕ) : ℝ)) =
      ((a : ℝ) / b) ^ j := by
    rw [mul_one_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, hpow, div_pow,
      mul_div_mul_right _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hb'.ne'))]
  have hq := quotient_ratio hu hpos (pow_pos hb' (L + 1))
  have hf := (ratio_steps hpos hlim j).sub (hq.const_mul ((a ^ j * b ^ (L + 1 - j) : ℕ) : ℝ))
  rw [hw, sub_self] at hf
  simpa only [Nat.cast_mul, sub_div, mul_div_assoc] using hf

/-- Para cualquier base positiva, un desfase sublineal da una potencia
de crecimiento subexponencial. Se calcula el logaritmo del cociente
antes de estimarlo, conservando la cancelación entre los dos exponentes. -/
theorem slow_power_ratio {u p q : ℕ → ℕ} (hpos : ∀ i, 0 < u i)
    (hd : Tendsto (fun k => ((p k : ℝ) - q k) / u k) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) : Slow u (mk fun k => x ^ (p k) / x ^ (q k)) := by
  intro ε hε
  have h := hd.mul_const (Real.log x)
  rw [zero_mul] at h
  have hnn : 0 ≤ mk (fun k => x ^ (p k) / x ^ (q k)) :=
    Germ.coe_le.mpr (Eventually.of_forall fun _ => div_nonneg
      (pow_nonneg hx.le _) (pow_nonneg hx.le _))
  rw [abs_of_nonneg hnn]
  apply Germ.coe_le.mpr
  apply Eventually.filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [h.eventually (gt_mem_nhds hε)] with k hk
  change ((p k : ℝ) - q k) / u k * Real.log x < ε at hk
  rw [div_mul_eq_mul_div] at hk
  rw [← Real.log_le_iff_le_exp (div_pos (pow_pos hx _) (pow_pos hx _)),
    Real.log_div (pow_ne_zero _ hx.ne') (pow_ne_zero _ hx.ne'),
    Real.log_pow, Real.log_pow, ← sub_mul]
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr (hpos k))).mp hk).le

/-- El factor exacto de desfase es una potencia de una unidad algebraica.
Todos sus conjugados tienen crecimiento subexponencial en u. -/
theorem offset_factor {u : ℕ → ℕ} (hu : StrictMono u) (hpos : ∀ i, 0 < u i)
    {a b : ℕ} (hb : 2 ≤ b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)))
    {E : Subfield ℝ} [NumberField E] (htE : t ∈ E) {L j : ℕ} (hj : j ≤ L + 1) :
    ∃ c : H, c ∈ R u hu E ∧ c ≠ 0 ∧
      (mk fun k => t ^ (u (k + j))) =
        (mk fun k => t ^ (u k / b ^ (L + 1))) ^ (a ^ j * b ^ (L + 1 - j)) * c := by
  let d := b ^ (L + 1)
  let W := a ^ j * b ^ (L + 1 - j)
  let p (k : ℕ) := u (k + j)
  let q (k : ℕ) := W * (u k / d)
  let e : E := ⟨t, htE⟩
  have he : IsIntegral ℤ e := t_integral e rfl
  have he0 : e ≠ 0 := fun h => t_pos.ne' (congrArg (fun v : E => (v : ℝ)) h)
  have hei : IsIntegral ℤ e⁻¹ := by
    have h : e⁻¹ = 1 + e := by
      apply Subtype.ext
      change t⁻¹ = 1 + t
      rw [t, inv_inv, Real.inv_goldenRatio]
      linarith only [Real.goldenRatio_add_goldenConj]
    rw [h]
    exact (isIntegral_one (R := ℤ) (B := E)).add he
  let v (k : ℕ) := e ^ (p k) / e ^ (q k)
  let c := mk (fun k => t ^ (p k) / t ^ (q k))
  refine ⟨c, mem_R_iff.mpr ⟨v, ?_, ?_, ?_⟩, ?_, ?_⟩
  · apply congrArg mk
    funext k
    change _ = E.subtype (e ^ (p k) / e ^ (q k))
    rw [map_div₀, map_pow, map_pow]
    rfl
  · intro k
    unfold v
    rw [div_eq_mul_inv, ← inv_pow]
    exact (he.pow _).mul (hei.pow _)
  · intro σ
    have hσ : 0 < ‖σ e‖ := norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr he0)
    simp only [v, map_div₀, map_pow, norm_div, norm_pow]
    exact slow_power_ratio hpos (offset_limit hu hpos hb hlim hj) hσ
  · have hc : 0 < c := Germ.coe_pos.mpr (Eventually.of_forall fun _ =>
      div_pos (pow_pos t_pos _) (pow_pos t_pos _))
    exact hc.ne'
  · unfold c
    rw [← map_pow, ← map_mul]
    apply congrArg mk
    funext k
    change t ^ (p k) = (t ^ (u k / d)) ^ W * (t ^ (p k) / t ^ (q k))
    rw [← pow_mul, Nat.mul_comm _ W, mul_div_cancel₀ _ (pow_ne_zero _ t_pos.ne')]

end Kepler.Moving
