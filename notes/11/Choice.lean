module
public import Core

@[expose] public section


/-!
# Choosing a scale for a height bound

The first admissible decimal scale is either the initial scale dictated by L
or at most twenty times the height threshold. The additive one in the
final bound also covers height zero.
-/
namespace Seam

private lemma step_bound (n : ℕ) (hn : 1 ≤ n) :
    scale (n+1) ≤ 20 * scale n := by
  unfold scale
  rw [pow_succ]
  calc
    _ ≤ (2*n) * (10^n * 10) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem choose_scale (ε : ℝ) (hε : 0 < ε) (L : ℕ) :
    ∃ K : ℕ, ∀ H : ℕ, ∃ N : ℕ, L ≤ N ∧ (H : ℝ) ≤ ε * (scale N : ℝ) ∧
      scale N ≤ K * (H+1) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hm : 1 ≤ ε * (M : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp hM).le
  refine ⟨scale (L+1) + 20*M, ?_⟩
  intro H
  have hex : ∃ n : ℕ, L+1 ≤ n ∧ M*H ≤ scale n := by
    let n := L+1 + M*H
    refine ⟨n, by unfold n; omega, ?_⟩
    have hle : M*H ≤ n := by unfold n; omega
    exact hle.trans (Nat.le_mul_of_pos_right n (by positivity))
  let n := Nat.find hex
  have hs : L+1 ≤ n ∧ M*H ≤ scale n := Nat.find_spec hex
  refine ⟨n, by omega, ?_, ?_⟩
  · calc
      (H : ℝ) = 1 * H := by rw [one_mul]
      _ ≤ ε * (M:ℝ) * H := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = ε * (↑(M*H) : ℝ) := by rw [Nat.cast_mul, mul_assoc]
      _ ≤ ε * (scale n : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hs.2) hε.le
  · by_cases he : n = L+1
    · rw [he]
      exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ (by omega))
    have hprev : scale (n-1) < M*H := by
      by_contra! hge
      exact Nat.find_min hex (show n-1 < n by omega) ⟨by omega, hge⟩
    calc
      scale n = scale ((n-1)+1) := by rw [Nat.sub_add_cancel (by omega)]
      _ ≤ 20 * scale (n-1) := step_bound _ (by omega)
      _ ≤ 20 * (M*H) := Nat.mul_le_mul_left _ hprev.le
      _ = 20*M*H := by rw [mul_assoc]
      _ ≤ _ := Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_succ _)

end Seam

#print axioms Seam.choose_scale
