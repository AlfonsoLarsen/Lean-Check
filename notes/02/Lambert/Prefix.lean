module

public import Lambert.Basic

/-!
# Denominador del prefijo de Lambert

Se usa el producto bruto de los denominadores de los primeros k términos.
El único factor adicional que exige la integralidad de la cola depende
del valor de la serie, pero no de la ventana ni del grado del auxiliar.
-/

@[expose] public section

open Filter Topology Kepler.Moving
namespace Kepler.Lambert

def prefixDen (B : ℕ) (u : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, (B ^ u i - 1)

theorem prefixDen_pos {B : ℕ} (hB : 2 ≤ B) {u : ℕ → ℕ} (hu : ∀ i, 0 < u i) (k : ℕ) :
    0 < prefixDen B u k := by
  apply Finset.prod_pos
  intro i _
  exact Nat.sub_pos_of_lt (one_lt_pow₀ (show 1 < B by omega) (hu i).ne')

theorem prefixDen_le (B : ℕ) (u : ℕ → ℕ) (k : ℕ) :
    prefixDen B u k ≤ B ^ (∑ i ∈ Finset.range k, u i) := by
  induction k with
  | zero => simp [prefixDen]
  | succ k ih =>
    unfold prefixDen at *
    rw [Finset.prod_range_succ, Finset.sum_range_succ, pow_add]
    exact Nat.mul_le_mul ih (Nat.sub_le _ _)

/-- Cada denominador individual divide el producto del prefijo. -/
theorem prefixDen_integral {B : ℕ} (hB : 2 ≤ B) {E : Type} [Field E] [CharZero E]
    {u : ℕ → ℕ} (hu : ∀ i, 0 < u i) (k : ℕ) :
    IsIntegral ℤ ((prefixDen B u k : E) * ∑ i ∈ Finset.range k, 1 / ((B : E) ^ u i - 1)) := by
  rw [Finset.mul_sum]
  apply IsIntegral.sum
  intro i hi
  have hpos : 1 < B ^ u i := one_lt_pow₀ (show 1 < B by omega) (hu i).ne'
  have hcast : ((B ^ u i - 1 : ℕ) : E) = (B : E) ^ u i - 1 := by
    rw [Nat.cast_sub hpos.le, Nat.cast_pow, Nat.cast_one]
  have hnz : ((B ^ u i - 1 : ℕ) : E) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hpos).ne'
  obtain ⟨m, hm⟩ : (B ^ u i - 1) ∣ prefixDen B u k :=
    Finset.dvd_prod_of_mem (fun j => B ^ u j - 1) hi
  rw [hm, Nat.cast_mul, ← hcast, one_div, mul_right_comm, mul_inv_cancel₀ hnz, one_mul]
  exact isIntegral_natCast m

theorem denominador_fijo {B : ℕ} (hB : 2 ≤ B) {E : Type} [Field E] [NumberField E]
    {u : ℕ → ℕ} (hu : ∀ i, 0 < u i) (s : E) :
    ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ,
      IsIntegral ℤ (((d * prefixDen B u k : ℕ) : E) * cola B u s k) := by
  obtain ⟨d, hd, h⟩ := Kepler.Fib.clear_finite (fun _ : Unit => s)
  have hs : IsIntegral ℤ ((d : E) * s) := h ()
  refine ⟨d, hd, fun k => ?_⟩
  rw [Nat.cast_mul, cola, mul_sub, mul_right_comm, mul_assoc (d : E) (prefixDen B u k : E)]
  exact (hs.mul (isIntegral_natCast _)).sub
    ((isIntegral_natCast d).mul (prefixDen_integral hB hu k))

/-- Si la razón límite es mayor que uno, el costo de limpiar el prefijo
a grado D es a lo sumo exponencial en D por el índice actual. -/
theorem costo_prefijo {B : ℕ} (hB : 2 ≤ B) {u : ℕ → ℕ} (hu : ∀ i, 0 < u i)
    {r : ℝ} (hr : 1 < r)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 r)) (d : ℕ) :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ k D : ℕ,
      ((d * prefixDen B u k : ℕ) : ℝ) ^ D ≤ R ^ (D * u k) := by
  obtain ⟨C, hC⟩ := Kepler.Plan.masa_prefijo hu hr hlim
  let R := max 2 (d : ℝ) * (B : ℝ) ^ C
  have h1 : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hR : 2 ≤ R := (le_max_left (2 : ℝ) (d : ℝ)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1))
  refine ⟨R, hR, fun k D => ?_⟩
  have hd : (d : ℝ) ≤ max 2 (d : ℝ) ^ (u k) :=
    (le_max_right _ _).trans (le_self_pow₀ (one_le_two.trans (le_max_left _ _)) (hu k).ne')
  have hp : (prefixDen B u k : ℝ) ≤ ((B : ℝ) ^ C) ^ (u k) := by
    rw [← pow_mul]
    exact_mod_cast (prefixDen_le B u k).trans (Nat.pow_le_pow_right (by omega) (hC k))
  rw [Nat.mul_comm D, pow_mul, Nat.cast_mul]
  apply pow_le_pow_left₀ (by positivity)
  unfold R
  rw [mul_pow]
  exact mul_le_mul hd hp (by positivity) (by positivity)

end Kepler.Lambert
