module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # El sistema lineal para el auxiliar de Fibonacci -/

@[expose] public section

namespace Kepler.Fib

/-- Las primeras `D^2 * B` condiciones lineales dejan un núcleo no trivial
entre los coeficientes de grados `i < D * B` y `j ≤ D` sobre cualquier cuerpo. -/
theorem jet_kernel {K : Type*} [Field K] {D B : ℕ} (hD : 0 < D) (hB : 0 < B)
    (M : Fin (D ^ 2 * B) → Fin (D * B) → Fin (D + 1) → K) :
    ∃ P : Fin (D * B) → Fin (D + 1) → K, P ≠ 0 ∧
      ∀ r, (∑ i, ∑ j, P i j * M r i j) = 0 := by
  let L : (Fin (D * B) → Fin (D + 1) → K) →ₗ[K] (Fin (D ^ 2 * B) → K) :=
    { toFun := fun P r ↦ ∑ i, ∑ j, P i j * M r i j
      map_add' := by
        intro P R
        funext r
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c P
        funext r
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  have hdim : Module.finrank K (Fin (D ^ 2 * B) → K) <
      Module.finrank K (Fin (D * B) → Fin (D + 1) → K) := by
    rw [Module.finrank_fin_fun, Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    rw [pow_two, mul_assoc D D B, mul_comm D (D * B)]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self D) (Nat.mul_pos hD hB)
  obtain ⟨P, hP, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hdim)
  exact ⟨P, hne, fun r ↦ congrFun (LinearMap.mem_ker.mp hP) r⟩

end Kepler.Fib
