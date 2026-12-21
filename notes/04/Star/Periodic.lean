module
public import Star.ProfileCore
public import Star.ProfileData
public import Star.ProfileGrowth

/-! The profile across a full period accounts for the new denominators. -/
@[expose] public section
open Seam Filter Topology Kepler.Moving
namespace Star

theorem fresh_periodic (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    {p a b : ℕ} (_hpos : 0 < p) (hab : b < a) (hb : 2 ≤ b) (hc : a.Coprime b)
    (ρ : ℕ → ℝ)
    (hl : ∀ j, Tendsto (fun k => (u (p*k+j) : ℝ) / u (p*k)) atTop (𝓝 (ρ j)))
    (hr : ∀ j, ∃ x y : ℕ, 0 < y ∧ ρ j = (x:ℝ)/y)
    (hcycle : ρ p = (a:ℝ)/b) : Fresh u (fun k => p*k) := by
  let v := fun k => u (p*k)
  have ht : Tendsto (fun k => (v (k+1):ℝ) / v k) atTop (𝓝 ((a:ℝ)/b)) := by
    simpa only [v,Nat.mul_add,Nat.mul_one,hcycle] using hl p
  have eq (j : ℕ) : ρ (p*j) = ((a:ℝ)/b)^j := by
    apply tendsto_nhds_unique (hl _)
    simpa only [v, Nat.mul_add] using ratio_steps (u := v) (fun k => hp _) ht j
  have hb0 : 0 < b := by omega
  refine fresh_of_unbounded ρ hl hr ?_ ?_
  · have hmono : Monotone ρ := by
      intro i j hij
      exact le_of_tendsto_of_tendsto (hl i) (hl j) (Eventually.of_forall fun k =>
        div_le_div_of_nonneg_right (by exact_mod_cast hu.monotone (Nat.add_le_add_left hij _))
          (Nat.cast_nonneg _))
    have h1 : (1:ℝ) < (a:ℝ)/b :=
      (one_lt_div (Nat.cast_pos.mpr hb0)).mpr (by exact_mod_cast hab)
    refine tendsto_atTop.2 fun C => ?_
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt C h1
    rw [← eq] at hj
    exact (eventually_ge_atTop (p*j)).mono (fun _ h => hj.le.trans (hmono h))
  · intro q hq
    refine ⟨p*q, ?_⟩
    rintro ⟨m,hm⟩
    rw [eq, div_pow, div_eq_div_iff
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr hb0.ne')) (Nat.cast_ne_zero.mpr hq.ne')] at hm
    have he : a^q*q = m*b^q := by exact_mod_cast hm
    have hd : b^q ∣ q := (hc.symm.pow q q).dvd_of_dvd_mul_left
      (show b^q ∣ a^q*q by rw [he]; exact dvd_mul_left _ _)
    exact (Nat.lt_pow_self (n := q) (a := b) hb).not_ge (Nat.le_of_dvd hq hd)

theorem profile_powers (α : ℂ) (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    {p a b : ℕ} (hpos : 0 < p) (hab : b < a) (hb : 2 ≤ b) (hc : a.Coprime b)
    (ρ : ℕ → ℝ)
    (hl : ∀ j, Tendsto (fun k => (u (p*k+j) : ℝ) / u (p*k)) atTop (𝓝 (ρ j)))
    (hr : ∀ j, ∃ x y : ℕ, 0 < y ∧ ρ j = (x:ℝ)/y)
    (hcycle : ρ p = (a:ℝ)/b) (hd : Tendsto (fun k => u (k+1) - u k) atTop atTop) :
    Transcendental ℚ (∑' k, α ^ u k) := by
  have hs : 1 < ρ p := by
    rw [hcycle,one_lt_div (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hab
  obtain ⟨s,h1,h2⟩ := exists_between hs
  have he : ∀ᶠ k in atTop, s * (u k : ℝ) ≤ (u (k+(p+p)) : ℝ) := by
    apply eventually_of_phases hpos
    intro i hi
    filter_upwards [((hl p).comp (tendsto_add_atTop_nat 1)).eventually (lt_mem_nhds h2)] with k hk
    have hm := ((lt_div_iff₀ (Nat.cast_pos.mpr (hp _))).mp
      (show s < (u (p*(k+1)+p):ℝ) / u (p*(k+1)) from hk)).le
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hu.monotone
      (by rw [Nat.mul_add,Nat.mul_one]; omega : p*k+i ≤ p*(k+1)))) (zero_le_one.trans h1.le)).trans
      (hm.trans (Nat.cast_le.mpr (hu.monotone (by rw [Nat.mul_add,Nat.mul_one]; omega))))
  exact powers_profile_of_goal powers_profile_core α ha ha0 ha1 u (fun k => p*k) hu hp
    (fun _ _ h => Nat.mul_lt_mul_of_pos_left h hpos)
    (fresh_periodic u hu hp hpos hab hb hc ρ hl hr hcycle)
    (mass_of_blocks hu hp (by omega : 0 < p+p) h1 he) hd

end Star
