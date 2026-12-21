module

public import Star.GridStable
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Detecting a single coordinate to first order

The change of variables from (P,T) to (P+T,P-T) makes exactly one
coordinate active in each row. A polynomial relation can therefore be
tested by a single partial derivative modulo the next power of the scale.
-/

@[expose] public section

namespace SeamAI

open Kepler.Moving MvPolynomial

variable {K : Type} [Field K] {S : Subring K} {U x y : K} {n : ℕ}

private lemma detect_sum (hx : Scaled S U n x) (hy : Scaled S U n y) :
    Scaled S U n (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a + b, S.add_mem ha hb, (mul_add _ _ _).symm⟩

private lemma detect_smul (hx : Scaled S U n x) (hy : y ∈ S) :
    Scaled S U n (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨a * y, S.mul_mem ha hy, mul_assoc _ _ _⟩

private lemma detect_quadratic (hU : U ∈ S) (hn : 0 < n)
    (hx : Scaled S U n x) (hy : Scaled S U n y) :
    Scaled S U (n + 1) (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  apply Scaled.weaken (i := n + n) _ hU (by omega)
  refine ⟨a * b, S.mul_mem ha hb, ?_⟩
  rw [pow_add]
  ring

variable [CharZero K] {z δ : Fin 2 → K}

/-- Rational polynomials preserve any subring containing the rational scalars. -/
lemma aeval_rat_mem (hrat : ∀ c : ℚ, algebraMap ℚ K c ∈ S)
    (hz : ∀ j, z j ∈ S) (H : MvPolynomial (Fin 2) ℚ) :
    aeval z H ∈ S := by
  induction H using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact hrat c
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact S.mul_mem hp (hz j)

/-- An increment concentrated in coordinate i modulo the next power of U
contributes precisely the partial derivative in that coordinate. -/
theorem scaled_taylor (hU : U ∈ S) (hn : 0 < n)
    (hrat : ∀ c : ℚ, algebraMap ℚ K c ∈ S) (hz : ∀ j, z j ∈ S)
    (hx : Scaled S U n x) (i : Fin 2)
    (hδ : ∀ j, Scaled S U (n + 1) (δ j - if j = i then x else 0))
    (H : MvPolynomial (Fin 2) ℚ) :
    Scaled S U (n + 1) (aeval (z + δ) H - aeval z H - x * aeval z (pderiv i H)) := by
  induction H using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, sub_self, pderiv_C, map_zero, mul_zero]
    exact ⟨0, S.zero_mem, (mul_zero _).symm⟩
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add]
    convert detect_sum hp hq using 1
    ring
  | mul_X p j hp =>
    have hd : Scaled S U n (δ j) := by
      have h := (hδ j).weaken hU (Nat.le_succ n)
      by_cases he : j = i
      · rw [ite_eq_left he] at h
        simpa only [sub_add_cancel] using detect_sum h hx
      · simpa only [ite_eq_right he, sub_zero] using h
    have hdS : δ j ∈ S := by
      obtain ⟨a, ha, he⟩ := hd
      rw [he]
      exact S.mul_mem (S.pow_mem hU n) ha
    have hb := detect_smul hp (S.add_mem (hz j) hdS)
    have hc := detect_smul (hδ j) (aeval_rat_mem hrat hz p)
    have he := detect_smul (detect_quadratic hU hn hx hd)
      (aeval_rat_mem hrat hz (pderiv i p))
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, map_mul, aeval_X, aeval_X,
      Pi.add_apply]
    by_cases hji : j = i
    · rw [ite_eq_left hji] at hc
      rw [hji, pderiv_X_self, map_one]
      subst j
      convert detect_sum (detect_sum hb hc) he using 1
      ring
    · rw [ite_eq_right hji] at hc
      rw [pderiv_X_of_ne hji, map_zero]
      convert detect_sum (detect_sum hb hc) he using 1
      ring

end SeamAI
