module

public import Kepler.Jet

/-! # Truncación de una fila geométrica

El argumento usa la ecuación funcional en un solo punto.
Cada iteración aumenta en al menos una unidad el orden del resto.
-/

@[expose] public section

namespace Kepler.Moving

open Polynomial

/-- Aproximación en potencias de U ^ b con coeficientes en R.
El resto, después de dividir formalmente por U ^ (w + 1), pertenece a S. -/
theorem one_trunc {K : Type} [Field K] (R S : Subring K) (hrs : R ≤ S)
    {U c s T : K} (huS : U ∈ S) (hc : c ∈ R) (hs : s ∈ R) (hT : T ∈ S)
    {b n : ℕ} (hb : 0 < b) (hn : 0 < n)
    (eq : T = U ^ (b * n) * c + s * (U ^ (b * n) * c) ^ 2 * T) (w : ℕ) :
    ∃ f : Polynomial K, (∀ i, f.coeff i ∈ R) ∧
      ∃ z ∈ S, T - f.eval (U ^ b) = U ^ (w + 1) * z := by
  let a : Polynomial R := X ^ n * C ⟨c, hc⟩
  have ha : (a.map R.subtype).eval (U ^ b) = U ^ (b * n) * c := by
    simp only [a, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      eval_mul, eval_pow, eval_X, eval_C, pow_mul]
    rfl
  let v := s * (U ^ (b * n - 1) * c) * (U ^ (b * n) * c)
  have hv : v ∈ S := S.mul_mem
    (S.mul_mem (hrs hs) (S.mul_mem (S.pow_mem huS _) (hrs hc)))
    (S.mul_mem (S.pow_mem huS _) (hrs hc))
  have hfactor : s * (U ^ (b * n) * c) ^ 2 = U * v := by
    have hpow : U ^ (b * n - 1) * U = U ^ (b * n) := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.mul_pos hb hn)]
    unfold v
    rw [show U * (s * (U ^ (b * n - 1) * c) * (U ^ (b * n) * c)) =
      s * ((U ^ (b * n - 1) * U) * c) * (U ^ (b * n) * c) by ring, hpow]
    ring
  have aux (k : ℕ) : ∃ f : Polynomial R, ∃ z ∈ S,
      T - (f.map R.subtype).eval (U ^ b) = U ^ k * z := by
    induction k with
    | zero =>
      exact ⟨0, T, hT, by simp⟩
    | succ k ih =>
      obtain ⟨f, z, hz, he⟩ := ih
      refine ⟨a + C (⟨s, hs⟩ : R) * a ^ 2 * f, v * z, S.mul_mem hv hz, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, map_C,
        Polynomial.map_pow, eval_add, eval_mul, eval_C, eval_pow, ha]
      change T - (U ^ (b * n) * c + s * (U ^ (b * n) * c) ^ 2 *
        (f.map R.subtype).eval (U ^ b)) = _
      conv_lhs => lhs; rw [eq]
      rw [add_sub_add_left_eq_sub, ← mul_sub, he, hfactor, pow_succ]
      ring
  obtain ⟨f, z, hz, h⟩ := aux (w + 1)
  refine ⟨f.map R.subtype, ?_, z, hz, h⟩
  intro i
  rw [coeff_map]
  exact (f.coeff i).property

end Kepler.Moving
