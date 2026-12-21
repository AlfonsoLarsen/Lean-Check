module
public import AI.Obstruction

/-! Algebraic elements over a field with bounded poles also have bounded poles. -/
@[expose] public section
open Polynomial
namespace RowAI

/-- Bound the pole of an integral element by one more than the largest
pole appearing among the lower coefficients of a monic equation. -/
theorem integral_pole {K : Type} [Field K] {S : Subring K} {X : K}
    (hval : ∀ v : K, v ∉ S → v⁻¹ ∈ S) (hx : X ∈ S) (hx0 : X ≠ 0)
    (htiny : ∀ v ∈ S, X*v ≠ -1)
    (B : Subfield K) (hB : ∀ c ∈ B, ∃ n : ℕ, X^n*c ∈ S) (y : K)
    (hy : IsIntegral B y) : ∃ n : ℕ, X^n*y ∈ S := by
  obtain ⟨P,hP,he⟩ := hy
  change P.eval₂ B.subtype y = 0 at he
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, map_one, one_mul] at he
  let c := fun j => B.subtype (P.coeff j)
  let d := P.natDegree
  change (∑ j ∈ Finset.range d, c j * y^j) + y^d = 0 at he
  choose pole hpole using fun j => hB (c j) (P.coeff j).property
  let N := (Finset.range d).sup pole
  have hc (j : ℕ) (hj : j ∈ Finset.range d) : X^N * c j ∈ S := by
    have hle : pole j ≤ N := Finset.le_sup hj
    have H := S.mul_mem (S.pow_mem hx (N - pole j)) (hpole j)
    rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle] at H
  refine ⟨N+1, ?_⟩
  by_contra hn
  have hy0 : y ≠ 0 := by
    intro h
    exact hn (by rw [h, mul_zero]; exact S.zero_mem)
  let v := (X^(N+1)*y)⁻¹
  have hv : v ∈ S := hval _ hn
  have hvy : X^(N+1)*v = y⁻¹ := by
    dsimp [v]
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx0), one_mul]
  have hyi : y⁻¹ ∈ S := hvy ▸ S.mul_mem (S.pow_mem hx _) hv
  let f := fun j => X^N * c j * v * (y⁻¹)^(d-(j+1))
  have hf (j : ℕ) (hj : j ∈ Finset.range d) : f j ∈ S :=
    S.mul_mem (S.mul_mem (hc j hj) hv) (S.pow_mem hyi _)
  apply htiny _ (S.sum_mem hf)
  rw [Finset.mul_sum]
  have hi (j : ℕ) (hj : j ∈ Finset.range d) : X * f j = c j * y^j * (y^d)⁻¹ := by
    have hle : j+1 ≤ d := Finset.mem_range.mp hj
    calc
      X * f j = c j * (X^(N+1)*v) * (y⁻¹)^(d-(j+1)) := by
        dsimp [f]
        rw [pow_succ]
        ring
      _ = c j * (y⁻¹)^(d-j) := by
        rw [hvy, mul_assoc, ← pow_succ', show d - (j+1) + 1 = d-j by omega]
      _ = c j * y^j * (y^d)⁻¹ := by
        rw [inv_pow, pow_sub₀ _ hy0 (by omega : j ≤ d), mul_inv_rev, inv_inv, mul_assoc]
  rw [Finset.sum_congr rfl hi, ← Finset.sum_mul, eq_neg_of_add_eq_zero_left he,
    neg_mul, mul_inv_cancel₀ (pow_ne_zero _ hy0)]

end RowAI
