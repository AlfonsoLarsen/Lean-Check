module

public import Lambert.Basic

/-! Especialización de la forma auxiliar en la base de Lambert. -/

@[expose] public section

open Filter Topology Kepler.Moving
namespace Kepler.Lambert
noncomputable section

/-- Una potencia de B limpia a la vez todos los coeficientes especializados.
La cota del grado en la primera variable da el exponente 4 D u(k). -/
theorem spec_clear {B : ℕ} (hB : 2 ≤ B) {E : Subfield ℝ} [NumberField E]
    {b L D : ℕ} {u : ℕ → ℕ}
    (v : Fin (D * (4 * b ^ L)) → Fin (D + 1) → ℕ → E)
    (hv : ∀ i j k, IsIntegral ℤ (v i j k)) (k : ℕ) (j : Fin (D + 1)) :
    IsIntegral ℤ (((B ^ (4 * (D * u k)) : ℕ) : E) * spec v ((B : E)⁻¹) u b L k j) := by
  have hB' : (B : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [spec, Finset.mul_sum]
  refine IsIntegral.sum _ fun i _ => ?_
  rw [Nat.cast_pow, mul_left_comm, ← pow_mul, ← pow_mul, ← Nat.mul_assoc _ b i.val, inv_pow,
    ← pow_sub₀ _ hB' (width_le (n := u k) i)]
  exact (hv i j k).mul ((isIntegral_natCast _).pow _)

/-- La evaluación de la forma auxiliar en los gérmenes coincide con la suma
de los coeficientes especializados por las potencias de la cola de Lambert. -/
theorem spec_eval {B : ℕ} {E : Subfield ℝ} {m D : ℕ} (v : Fin m → Fin (D + 1) → ℕ → E)
    (a : E) (u : ℕ → ℕ) (b L : ℕ) (ha : (a : ℝ) = t B)
    (P : Fin m → Fin (D + 1) → H) (hv : ∀ i j, P i j = mk (fun k => (v i j k : ℝ))) :
    mk (fun k => ∑ j, (spec v a u b L k j : ℝ) * tail B u k ^ j.val) =
      Kepler.Fib.evalAux P ((mk fun k => t B ^ (u k / b ^ (L + 1))) ^ b) (mk (tail B u)) := by
  let Z (k : ℕ) := (t B ^ (u k / b ^ (L + 1))) ^ b
  have he (k : ℕ) :
      (∑ j, (spec v a u b L k j : ℝ) * tail B u k ^ j.val) =
      ∑ i, ∑ j, (v i j k : ℝ) * (Z k) ^ i.val * (tail B u k) ^ j.val := by
    rw [Finset.sum_comm (s := Finset.univ (α := Fin m)) (t := Finset.univ (α := Fin (D + 1)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    change E.subtype (∑ i, v i j k * ((a ^ (u k / b ^ (L + 1))) ^ b) ^ i.val) * _ = _
    simp only [map_sum, map_mul, map_pow, Subfield.subtype_apply, ha, Finset.sum_mul, Z]
  let A (i : Fin m) (j : Fin (D + 1)) (k : ℕ) :=
    (v i j k : ℝ) * (Z k) ^ i.val * (tail B u k) ^ j.val
  have hsum : (fun k => ∑ j, (spec v a u b L k j : ℝ) * tail B u k ^ j.val) =
      ∑ i, ∑ j, A i j := by
    funext k
    simp only [Finset.sum_apply]
    exact he k
  rw [hsum]
  simp only [map_sum, Kepler.Fib.evalAux]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => by rw [hv]; rfl)

end
end Kepler.Lambert
