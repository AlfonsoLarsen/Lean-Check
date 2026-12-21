module

public import Lambert.Fractions

/-! El coste conjunto de los dos signos del desfase se controla en Fr. -/

@[expose] public section

open Filter Topology Kepler.Moving
namespace Kepler.Lambert

/-- La parte positiva de un desfase sublineal también es sublineal. -/
theorem offset_nat {u p q : ℕ → ℕ}
    (hd : Tendsto (fun k => ((p k : ℝ) - q k) / u k) atTop (𝓝 0)) :
    Tendsto (fun k => (((p k - q k : ℕ) : ℝ) - (0 : ℕ)) / u k) atTop (𝓝 0) := by
  have ht := hd.abs
  rw [abs_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro k
    simp only [Nat.cast_zero, sub_zero]
    positivity
  · intro k
    simp only [Nat.cast_zero, sub_zero]
    by_cases h : q k ≤ p k
    · rw [Nat.cast_sub h]
      exact le_abs_self _
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero, zero_div]
      exact abs_nonneg _

theorem diff_mem {B : ℕ} (hB : 2 ≤ B) {u p q : ℕ → ℕ}
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (hd : Tendsto (fun k => ((p k : ℝ) - q k) / u k) atTop (𝓝 0))
    (E : Subfield ℝ) [NumberField E] :
    (mk fun k => (B : ℝ) ^ (p k - q k)) ∈ R u hu E := by
  refine mem_R_iff.mpr ⟨fun k => (B : E) ^ (p k - q k), ?_,
    fun k => (isIntegral_natCast B).pow _, fun σ => ?_⟩
  · simp
  · simp only [map_pow, map_natCast, norm_pow, Complex.norm_natCast]
    have hx : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
    simpa only [pow_zero, div_one] using
      (slow_power_ratio (p := fun k => p k - q k) (q := fun _ => 0) hp (offset_nat hd) hx)

theorem factor_mem {B : ℕ} (hB : 2 ≤ B) {u p q : ℕ → ℕ}
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (hd : Tendsto (fun k => ((p k : ℝ) - q k) / u k) atTop (𝓝 0))
    (E : Subfield ℝ) [NumberField E] :
    (mk fun k => t B ^ p k / t B ^ q k) ∈ Fr u hu E := by
  have hd' : Tendsto (fun k => ((q k : ℝ) - p k) / u k) atTop (𝓝 0) := by
    simpa only [← neg_div, neg_sub, neg_zero] using hd.neg
  have hx : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < mk (fun k => (B : ℝ) ^ (p k - q k)) :=
    Germ.coe_pos.mpr (Eventually.of_forall fun _ => pow_pos hx _)
  refine mem_Fr_iff.mpr ⟨_, diff_mem hB hu hp hd E, hpos.ne', ?_⟩
  suffices (mk fun k => (B : ℝ) ^ (p k - q k)) *
      (mk fun k => t B ^ p k / t B ^ q k) = mk (fun k => (B : ℝ) ^ (q k - p k)) by
    rw [this]
    exact diff_mem hB hu hp hd' E
  rw [← map_mul]
  apply congrArg mk
  funext k
  simp only [Pi.mul_apply, t, inv_pow, inv_div_inv, ← mul_div_assoc]
  rw [div_eq_iff (pow_ne_zero _ hx.ne'), ← pow_add, ← pow_add,
    show p k - q k + q k = q k - p k + p k by omega]

/-- Exactitud del desfase incluso cuando cambia de signo infinitas veces. -/
theorem offset_factor {B : ℕ} (hB : 2 ≤ B)
    {u : ℕ → ℕ} (hu : StrictMono u) (hpos : ∀ i, 0 < u i)
    {a b : ℕ} (hb : 2 ≤ b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)))
    (E : Subfield ℝ) [NumberField E] {L j : ℕ} (hj : j ≤ L + 1) :
    ∃ c : H, c ∈ Fr u hu E ∧ c ≠ 0 ∧
      (mk fun k => t B ^ (u (k + j))) =
        (mk fun k => t B ^ (u k / b ^ (L + 1))) ^ (a ^ j * b ^ (L + 1 - j)) * c := by
  let d := b ^ (L + 1)
  let W := a ^ j * b ^ (L + 1 - j)
  let p (k : ℕ) := u (k + j)
  let q (k : ℕ) := W * (u k / d)
  let c := mk (fun k => t B ^ (p k) / t B ^ (q k))
  have hc : 0 < c := Germ.coe_pos.mpr (Eventually.of_forall fun _ =>
    div_pos (pow_pos (t_pos hB) _) (pow_pos (t_pos hB) _))
  refine ⟨c, factor_mem hB hu hpos (offset_limit hu hpos hb hlim hj) E, hc.ne', ?_⟩
  unfold c
  rw [← map_pow, ← map_mul]
  apply congrArg mk
  funext k
  change t B ^ (p k) = (t B ^ (u k / d)) ^ W * (t B ^ (p k) / t B ^ (q k))
  rw [← pow_mul, Nat.mul_comm _ W, mul_div_cancel₀ _ (pow_ne_zero _ (t_pos hB).ne')]

end Kepler.Lambert
