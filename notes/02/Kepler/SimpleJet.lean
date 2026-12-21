module

public import Kepler.Kernel

/-! # Un auxiliar cuyo jet derivado es no nulo -/

@[expose] public section

namespace Kepler.Fib

/-- Coeficientes de la derivada respecto de Y en el mismo rectángulo.
La columna de grado D queda en cero. -/
def dy {K : Type*} [Field K] {D B : ℕ} (P : Fin (D * B) → Fin (D + 1) → K) :
    Fin (D * B) → Fin (D + 1) → K :=
  fun i j ↦ if h : j.val + 1 < D + 1 then
    ((j.val + 1 : ℕ) : K) * P i ⟨j.val + 1, h⟩ else 0

/-- En característica cero, un auxiliar del núcleo sin dependencia efectiva
en Y es nulo. La columna constante se recupera en las primeras D * B filas. -/
theorem zero_of_dy_eq_zero {K : Type*} [Field K] [CharZero K] {D B : ℕ}
    (hD : 0 < D) (M : Fin (D ^ 2 * B) → Fin (D * B) → Fin (D + 1) → K)
    (hM : ∀ r i, M r i 0 = if r.val = i.val then 1 else 0)
    (P : Fin (D * B) → Fin (D + 1) → K)
    (hP : ∀ r, (∑ i, ∑ j, P i j * M r i j) = 0)
    (hd : dy (D := D) (B := B) P = 0) : P = 0 := by
  have hpos (i : Fin (D * B)) (j : Fin (D + 1)) (hj : j ≠ 0) : P i j = 0 := by
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    have h := congrFun (congrFun hd i) k.castSucc
    have hk : k.castSucc.val + 1 < D + 1 := k.succ.isLt
    rw [dy, dite_eq_left hk] at h
    change ((k.val + 1 : ℕ) : K) * P i k.succ = 0 at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k.val))
  have hsize : D * B ≤ D ^ 2 * B := by
    rw [pow_two]
    exact Nat.mul_le_mul_right B (Nat.le_mul_of_pos_left D hD)
  funext i j
  by_cases hj : j = 0
  · subst j
    let r : Fin (D ^ 2 * B) := ⟨i.val, i.isLt.trans_le hsize⟩
    have hrow (l : Fin (D * B)) : (∑ k, P l k * M r l k) = P l 0 * M r l 0 := by
      apply Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)
      intro k _ hk
      rw [hpos l k hk, zero_mul]
    have h := hP r
    simp only [hrow, hM] at h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at h
    · simpa [r] using h
    · intro l _ hl
      rw [ite_eq_right (show r.val ≠ l.val from fun he ↦ hl (Fin.ext he.symm)), mul_zero]
  · exact hpos i j hj

/-- Con la columna constante normalizada, se puede anular el jet del
auxiliar sin anular simultáneamente el de su derivada respecto de Y. -/
theorem simple_jet {K : Type*} [Field K] [CharZero K] {D B : ℕ}
    (hD : 0 < D) (hB : 0 < B)
    (M : Fin (D ^ 2 * B) → Fin (D * B) → Fin (D + 1) → K)
    (hM : ∀ r i, M r i 0 = if r.val = i.val then 1 else 0) :
    ∃ P : Fin (D * B) → Fin (D + 1) → K, P ≠ 0 ∧
      (∀ r, (∑ i, ∑ j, P i j * M r i j) = 0) ∧
      ∃ r, (∑ i, ∑ j, dy (D := D) (B := B) P i j * M r i j) ≠ 0 := by
  by_contra hbad
  -- Si la derivación preservara el núcleo, el descenso en la cota del
  -- grado obligaría a que todos los auxiliares del núcleo fueran cero.
  have kill : ∀ n : ℕ, ∀ P : Fin (D * B) → Fin (D + 1) → K,
      (∀ r, (∑ i, ∑ j, P i j * M r i j) = 0) →
      (∀ i j, n ≤ j.val → P i j = 0) → P = 0 := by
    intro n
    induction n with
    | zero =>
      intro P _ hdeg
      exact funext fun i ↦ funext fun j ↦ hdeg i j (Nat.zero_le _)
    | succ n ih =>
      intro P hP hdeg
      by_cases hz : P = 0
      · exact hz
      apply zero_of_dy_eq_zero hD M hM P hP
      apply ih
      · intro r
        by_contra h
        exact hbad ⟨P, hz, hP, r, h⟩
      · intro i j hj
        unfold dy
        split
        · rw [hdeg i _ (Nat.succ_le_succ hj), mul_zero]
        · rfl
  obtain ⟨P, hne, hP⟩ := jet_kernel hD hB M
  exact hne (kill (D + 1) P hP fun _ j hj ↦ (Nat.not_le_of_lt j.isLt hj).elim)

end Kepler.Fib
