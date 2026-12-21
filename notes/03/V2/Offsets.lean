module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi

/-! # Desfases sublineales en ventanas de longitud fija -/

@[expose] public section

open Filter Topology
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

end Kepler.Moving
