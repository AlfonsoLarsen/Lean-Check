module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Prefix mass estimate extracted from the moving-window argument. -/
@[expose] public section
open Filter Topology
namespace Kepler.Plan

/-- La masa de los índices anteriores está acotada por un múltiplo fijo
del índice actual, también cuando el crecimiento geométrico es solo asintótico. -/
theorem masa_prefijo {u : ℕ → ℕ} (hu : ∀ i, 0 < u i) {r : ℝ} (hr : 1 < r)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 r)) :
    ∃ C : ℕ, ∀ k : ℕ, (∑ i ∈ Finset.range k, u i) ≤ C * u k := by
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds hsr))
  obtain ⟨c,hc⟩ := exists_nat_gt (1 / (s - 1))
  let C := c + ∑ i ∈ Finset.range k₀, u i
  have hC : 1 ≤ (C : ℝ) * (s - 1) := by
    apply (div_le_iff₀ (sub_pos.mpr hs)).mp
    exact hc.le.trans (by exact_mod_cast (show c ≤ C by unfold C; omega))
  have init (k : ℕ) (hk : k ≤ k₀) : (∑ i ∈ Finset.range k, u i) ≤ C * u k := by
    have he : (∑ i ∈ Finset.range k, u i) ≤ ∑ i ∈ Finset.range k₀, u i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hk)
    exact he.trans ((Nat.le_add_left _ c).trans (Nat.le_mul_of_pos_right C (hu k)))
  refine ⟨C, fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < k₀
    · exact init _ hk
    have hpos : (0:ℝ) < u k := by exact_mod_cast hu k
    have hstep := (lt_div_iff₀ hpos).mp (hk₀ k (le_of_not_gt hk))
    have he : (C : ℝ) * u k + u k ≤ C * (u (k + 1) : ℝ) := by
      have hj := mul_le_mul_of_nonneg_right hC hpos.le
      have hl := mul_le_mul_of_nonneg_left hstep.le (Nat.cast_nonneg (α := ℝ) C)
      nlinarith only [hj,hl]
    rw [Finset.sum_range_succ]
    exact (Nat.add_le_add_right ih _).trans (by exact_mod_cast he)

end Kepler.Plan
