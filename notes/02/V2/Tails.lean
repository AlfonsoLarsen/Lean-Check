module

public import V2.Base
public import V2.Slow

/-! Uniform comparison of the normalized Fibonacci terms and tails with their Binet scales. -/

@[expose] public section

open Filter Kepler.Fib
namespace Kepler.Moving
noncomputable section

def tail (u : ℕ → ℕ) (k : ℕ) : ℝ :=
  Kepler.Plan.cola u (∑' i, 1 / (Nat.fib (u i) : ℝ)) (Real.sqrt 5) k

def term (u : ℕ → ℕ) (k : ℕ) : ℝ :=
  1 / (Nat.fib (u k) : ℝ) / Real.sqrt 5

theorem tail_eq_tsum (u : ℕ → ℕ) (hu : StrictMono u) (k : ℕ) :
    tail u k = ∑' i, term u (i + k) := by
  unfold tail Kepler.Plan.cola term
  rw [← (series_summable hu).sum_add_tsum_nat_add k, add_sub_cancel_left, tsum_div_const]

theorem tail_window (u : ℕ → ℕ) (hu : StrictMono u) (k m : ℕ) :
    tail u k - ∑ j ∈ Finset.range m, term u (k + j) = tail u (k + m) := by
  have hs : Summable (fun i => term u (i + k)) :=
    ((summable_nat_add_iff k).mpr (series_summable hu)).div_const (Real.sqrt 5)
  rw [tail_eq_tsum u hu k, tail_eq_tsum u hu (k + m), ← hs.sum_add_tsum_nat_add m]
  have hs' : (∑ j ∈ Finset.range m, term u (k + j)) = ∑ j ∈ Finset.range m, term u (j + k) :=
    Finset.sum_congr rfl (fun j _ => by rw [Nat.add_comm k j])
  rw [hs', add_sub_cancel_left]
  simp only [Nat.add_assoc, Nat.add_comm m k]

/-- Binet's denominator lies between 1 − t and 2. -/
theorem term_bounds (u : ℕ → ℕ) (hp : ∀ i, 0 < u i) (k : ℕ) :
    t ^ u k / 2 ≤ term u k ∧ term u k ≤ t ^ u k / (1 - t) := by
  have hd := denom_ge (u k) (hp k)
  have hd0 := (sub_pos.mpr t_lt_one).trans_le hd
  have hs : |(-1 : ℝ) ^ u k * t ^ (2 * u k)| ≤ 1 := by
    rw [abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (pow_nonneg t_pos.le _)]
    exact pow_le_one₀ t_pos.le t_lt_one.le
  have hd2 : 1 - (-1 : ℝ) ^ u k * t ^ (2 * u k) ≤ 2 := by
    linarith only [(abs_le.mp hs).1]
  rw [term, binet_recip _ (hp k)]
  exact ⟨div_le_div_of_nonneg_left (pow_nonneg t_pos.le _) hd0 hd2,
    div_le_div_of_nonneg_left (pow_nonneg t_pos.le _) (sub_pos.mpr t_lt_one) hd⟩

theorem tail_nonneg (u : ℕ → ℕ) (hu : StrictMono u) (k : ℕ) : 0 ≤ tail u k := by
  rw [tail_eq_tsum u hu k]
  exact tsum_nonneg (fun i => by unfold term; positivity)

/-- The first nonnegative term supplies the lower bound. The upper bound sums a geometric
majorant using only strict monotonicity, with no condition on the size of the gaps. -/
theorem tail_bounds (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ i, 0 < u i) (k : ℕ) :
    t ^ u k / 2 ≤ tail u k ∧ tail u k ≤ t ^ u k * ((1 - t)⁻¹ / (1 - t)) := by
  constructor
  · have hw := tail_window u hu k 1
    simp at hw
    exact (term_bounds u hp k).1.trans (sub_nonneg.mp (hw.symm ▸ tail_nonneg u hu (k + 1)))
  · have shift (i : ℕ) : u k + i ≤ u (i + k) := by
      induction i with
      | zero => simp
      | succ i ih =>
        exact lt_of_le_of_lt ih (hu (show i + k < i.succ + k by omega))
    have hs : Summable (fun i => term u (i + k)) :=
      ((summable_nat_add_iff k).mpr (series_summable hu)).div_const (Real.sqrt 5)
    have hg := ((summable_geometric_of_lt_one t_pos.le t_lt_one).mul_left
      (t ^ u k)).div_const (1 - t)
    rw [tail_eq_tsum u hu k, ← mul_div_assoc, ← tsum_geometric_of_lt_one t_pos.le t_lt_one,
      ← tsum_mul_left, ← tsum_div_const]
    refine hs.tsum_le_tsum (fun i => ?_) hg
    rw [← pow_add]
    exact (term_bounds u hp (i + k)).2.trans (div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one t_pos.le t_lt_one.le (shift i)) (sub_pos.mpr t_lt_one).le)

/-- A uniformly bounded positive quotient bounded away from zero gives a slow unit. -/
theorem scale_bounded (u : ℕ → ℕ) (hu : StrictMono u) (f g : ℕ → ℝ) (C : ℝ)
    (hg : ∀ k, 0 < g k) (hb : ∀ k, g k / 2 ≤ f k ∧ f k ≤ g k * C) :
    ∃ h : H, h ∈ S u hu ∧ h⁻¹ ∈ S u hu ∧ h ≠ 0 ∧ mk f = mk g * h := by
  let r := fun k => f k / g k
  have rl (k : ℕ) : (2 : ℝ)⁻¹ ≤ r k := by
    apply (le_div_iff₀' (hg k)).mpr
    rw [← div_eq_mul_inv]
    exact (hb k).1
  have ru (k : ℕ) : r k ≤ C := (div_le_iff₀' (hg k)).mpr (hb k).2
  have rp (k : ℕ) : 0 < r k := (by norm_num : (0 : ℝ) < 2⁻¹).trans_le (rl k)
  have hm : 0 < mk r := Germ.coe_lt.mpr (Eventually.of_forall rp)
  refine ⟨mk r, ?_, ?_, hm.ne', ?_⟩
  · apply slow_of_abs_le_const u hu (c := C)
    rw [abs_of_pos hm]
    exact Germ.coe_le.mpr (Eventually.of_forall ru)
  · apply slow_of_abs_le_const u hu (c := 2)
    rw [abs_of_pos (inv_pos.mpr hm)]
    change mk (fun k => (r k)⁻¹) ≤ mk (fun _ => 2)
    exact Germ.coe_le.mpr (Eventually.of_forall fun k => inv_le_of_inv_le₀ (by norm_num) (rl k))
  · rw [← map_mul]
    apply congrArg mk
    funext k
    exact (mul_div_cancel₀ (f k) (hg k).ne').symm

theorem tail_scaled (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ i, 0 < u i) (j : ℕ) :
    ∃ h : H, h ∈ S u hu ∧ h⁻¹ ∈ S u hu ∧ h ≠ 0 ∧
      mk (fun k => tail u (k + j)) = (mk fun k => t ^ u (k + j)) * h :=
  scale_bounded u hu _ _ ((1 - t)⁻¹ / (1 - t)) (fun _ => pow_pos t_pos _)
    (fun k => tail_bounds u hu hp (k + j))

theorem term_scaled (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ i, 0 < u i) (j : ℕ) :
    ∃ h : H, h ∈ S u hu ∧
      mk (fun k => term u (k + j)) = (mk fun k => t ^ u (k + j)) * h := by
  obtain ⟨h, hh, _, _, he⟩ := scale_bounded u hu (fun k => term u (k + j))
    (fun k => t ^ u (k + j)) (1 - t)⁻¹ (fun _ => pow_pos t_pos _)
    (fun k => by rw [← div_eq_mul_inv]; exact term_bounds u hp (k + j))
  exact ⟨h, hh, he⟩

end
end Kepler.Moving
