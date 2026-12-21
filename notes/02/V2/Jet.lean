module

public import Kepler.Jet

/-! # Un auxiliar con coeficientes en el subanillo de partida

Se resuelve el sistema sobre el subcuerpo generado por el subanillo.
Al limpiar los denominadores, un mismo escalar no nulo multiplica
tanto el auxiliar como su derivada en la segunda variable.
-/

@[expose] public section

namespace Kepler.Moving

open Polynomial Kepler.Fib

variable {K : Type} [Field K]

lemma shifted_power_mem (R : Subring K) (f : Polynomial K)
    (hf : ∀ i, f.coeff i ∈ R) (i j : ℕ) :
    ∀ r, (X ^ i * f ^ j).coeff r ∈ R := by
  induction j with
  | zero =>
    intro r
    rw [pow_zero, mul_one, coeff_X_pow]
    split
    · exact R.one_mem
    · exact R.zero_mem
  | succ j ih =>
    intro r
    rw [pow_succ, ← mul_assoc, coeff_mul]
    exact R.sum_mem fun a _ => R.mul_mem (ih a.1) (hf a.2)

/-- La sustitución conserva los coeficientes en el subanillo. -/
lemma composed_mem (R : Subring K) {m n : ℕ}
    (P : Fin m → Fin n → K) (f : Polynomial K)
    (hP : ∀ i j, P i j ∈ R) (hf : ∀ i, f.coeff i ∈ R) :
    ∀ r, (composed P f).coeff r ∈ R := by
  intro r
  rw [coeff_composed]
  exact R.sum_mem fun i _ => R.sum_mem fun j _ =>
    R.mul_mem (hP i j) (shifted_power_mem R f hf i.val j.val r)

lemma common_denominator (R : Subring K) {ι : Type} [Finite ι]
    (q : ι → Subfield.closure (R : Set K)) :
    ∃ d : K, d ≠ 0 ∧ ∀ i, d * (q i : K) ∈ R := by
  classical
  let _ := Fintype.ofFinite ι
  have hden (i : ι) : ∃ b : K, b ≠ 0 ∧ b ∈ R ∧ b * (q i : K) ∈ R := by
    have h := Subfield.mem_closure_iff.mp (q i).property
    rw [Subring.closure_eq] at h
    obtain ⟨a, ha, b, hb, hab⟩ := h
    by_cases hz : b = 0
    · refine ⟨1, one_ne_zero, R.one_mem, ?_⟩
      rw [← hab, hz, div_zero, mul_zero]
      exact R.zero_mem
    · refine ⟨b, hz, hb, ?_⟩
      rw [← hab, mul_div_cancel₀ a hz]
      exact ha
  choose b hb using hden
  refine ⟨∏ i, b i, Finset.prod_ne_zero_iff.mpr (fun i _ => (hb i).1), ?_⟩
  intro i
  rw [← Finset.prod_erase_mul Finset.univ b (Finset.mem_univ i), mul_assoc]
  exact R.mul_mem (R.prod_mem fun j _ => (hb j).2.1) (hb i).2.2

/-- Anulación de los primeros D²B coeficientes con un auxiliar integral
sobre el subanillo elegido y derivada de orden estrictamente menor. -/
theorem integral_jet [CharZero K] (R : Subring K) {D B : ℕ}
    (hD : 0 < D) (hB : 0 < B) (f : Polynomial K) (hf : ∀ i, f.coeff i ∈ R) :
    ∃ P : Fin (D * B) → Fin (D + 1) → K,
      (∀ i j, P i j ∈ R) ∧
      (∀ r : ℕ, r < D ^ 2 * B → (composed P f).coeff r = 0) ∧
      ∃ r : ℕ, r < D ^ 2 * B ∧
        (composed (dy (D := D) (B := B) P) f).coeff r ≠ 0 := by
  let L := Subfield.closure (R : Set K)
  let M (r : Fin (D ^ 2 * B)) (i : Fin (D * B)) (j : Fin (D + 1)) : L :=
    ⟨(X ^ i.val * f ^ j.val).coeff r.val,
      Subfield.subset_closure (shifted_power_mem R f hf i.val j.val r.val)⟩
  have hM (r : Fin (D ^ 2 * B)) (i : Fin (D * B)) :
      M r i 0 = if r.val = i.val then 1 else 0 := by
    apply L.subtype_injective
    rw [apply_ite L.subtype, map_one, map_zero]
    change (X ^ i.val * f ^ (0 : Fin (D + 1)).val).coeff r.val = _
    rw [Fin.val_zero, pow_zero, mul_one, coeff_X_pow]
  obtain ⟨Q, _, hQ, r, hr⟩ := simple_jet hD hB M hM
  obtain ⟨d, hd, hdQ⟩ := common_denominator R
    (fun ij : Fin (D * B) × Fin (D + 1) => Q ij.1 ij.2)
  let liftP (A : Fin (D * B) → Fin (D + 1) → L) :=
    fun i j => d * L.subtype (A i j)
  have hcoeff (A : Fin (D * B) → Fin (D + 1) → L) (s : Fin (D ^ 2 * B)) :
      (composed (liftP A) f).coeff s.val =
        d * L.subtype (∑ i, ∑ j, A i j * M s i j) := by
    rw [coeff_composed]
    simp only [map_sum, map_mul, Finset.mul_sum, liftP, mul_assoc]
    rfl
  have hdy : dy (D := D) (B := B) (liftP Q) =
      liftP (dy (D := D) (B := B) Q) := by
    funext i j
    unfold liftP dy
    split
    · rw [map_mul, map_natCast, mul_left_comm]
    · rw [map_zero, mul_zero]
  refine ⟨liftP Q, fun i j => hdQ (i, j), ?_, r.val, r.isLt, ?_⟩
  · intro s hs
    exact (hcoeff Q ⟨s, hs⟩).trans (by rw [hQ, map_zero, mul_zero])
  · rw [hdy, hcoeff]
    exact mul_ne_zero hd ((map_ne_zero_iff L.subtype L.subtype_injective).mpr hr)

end Kepler.Moving
