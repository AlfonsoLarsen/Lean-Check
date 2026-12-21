module
public import AI.Obstruction
public import AI.Newton

/-! Precision transfer and pole clearing between two nested grids. -/

@[expose] public section
open Kepler.Moving Star SeamAI
namespace RowAI

theorem grid_scaled {K : Type} [Field K] {S : Subring K} {t X c : K} {d : ℕ}
    (_ht : t ∈ S) (hc : c⁻¹ ∈ S) (hc0 : c ≠ 0) (he : X = t^d*c) (n : ℕ)
    {z : K} (hz : Scaled S t (d*n) z) : Scaled S X n z := by
  obtain ⟨v,hv,rfl⟩ := hz
  refine ⟨(c⁻¹)^n * v,S.mul_mem (S.pow_mem hc n) hv,?_⟩
  rw [he, mul_pow, ← pow_mul, inv_pow, mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero n hc0)]

theorem grid_pole {K : Type} [Field K] {S : Subring K} {R : Subfield K}
    {t X c : K} {d : ℕ} (hrs : R.toSubring ≤ S) (ht : t ∈ S) (ht0 : t ≠ 0)
    (hst : Stable S t) (hc : c ∈ R) (he : X = t^d*c) (hd : 0 < d)
    (y : K) (hy : y ∈ Subfield.closure ((R : Set K) ∪ {t})) : ∃ n : ℕ, X^n*y ∈ S := by
  by_cases hy0 : y = 0
  · exact ⟨0, by rw [hy0, mul_zero]; exact S.zero_mem⟩
  obtain ⟨i,j,hij⟩ := initial_baseField hrs ht0 ht hst (show 0 < 1 by decide) y
    (by rwa [pow_one]) hy0
  rw [one_mul,one_mul] at hij
  have hj := scMem ht (hij.scaled ht)
  have hle : j ≤ d*j := Nat.le_mul_of_pos_left j hd
  refine ⟨j, ?_⟩
  rw [he,mul_pow,← pow_mul,show d*j = (d*j-j)+j by omega,pow_add,
    mul_right_comm _ (c^j),mul_assoc (t^(d*j-j)) (t^j) y]
  exact S.mul_mem (S.mul_mem (S.pow_mem ht _) hj) (S.pow_mem (hrs hc) _)

end RowAI
