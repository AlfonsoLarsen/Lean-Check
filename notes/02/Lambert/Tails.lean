module

public import Lambert.Basic

/-! Términos y colas de la serie de Lambert en la escala geométrica B⁻ⁿ. -/

@[expose] public section

open Filter Topology Kepler.Moving
namespace Kepler.Lambert
noncomputable section

/-- El denominador de la serie geométrica permanece separado de cero. -/
theorem denom_ge {B : ℕ} (hB : 2 ≤ B) {n : ℕ} (hn : 0 < n) :
    1 - t B ≤ 1 - t B ^ n :=
  sub_le_sub_left (pow_le_of_le_one (t_pos hB).le (t_lt_one hB).le hn.ne') _

theorem term_eq {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hp : ∀ i, 0 < u i) (k : ℕ) :
    term B u k = t B ^ u k / (1 - t B ^ u k) := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have h₁ := sub_pos.mpr (one_lt_pow₀ hb (hp k).ne')
  have h₂ := (sub_pos.mpr (t_lt_one hB)).trans_le (denom_ge hB (hp k))
  have hinv : t B ^ u k * (B : ℝ) ^ u k = 1 := by
    rw [← mul_pow, t, inv_mul_cancel₀ (zero_lt_one.trans hb).ne', one_pow]
  rw [term, div_eq_div_iff h₁.ne' h₂.ne', one_mul, mul_sub, hinv, mul_one]

theorem term_bounds {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hp : ∀ i, 0 < u i) (k : ℕ) :
    t B ^ u k / 2 ≤ term B u k ∧ term B u k ≤ t B ^ u k / (1 - t B) := by
  have hd := denom_ge hB (hp k)
  have h₀ := sub_pos.mpr (t_lt_one hB)
  have ht := pow_nonneg (t_pos hB).le (u k)
  rw [term_eq hB u hp k]
  exact ⟨div_le_div_of_nonneg_left ht (h₀.trans_le hd)
      ((sub_le_self _ ht).trans one_le_two),
    div_le_div_of_nonneg_left ht h₀ hd⟩

theorem term_nonneg {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hp : ∀ i, 0 < u i) (k : ℕ) :
    0 ≤ term B u k :=
  (div_nonneg (pow_nonneg (t_pos hB).le _) (by norm_num : (0 : ℝ) ≤ 2)).trans
    (term_bounds hB u hp k).1

theorem series_summable {B : ℕ} (hB : 2 ≤ B) {u : ℕ → ℕ} (hu : StrictMono u)
    (hp : ∀ i, 0 < u i) : Summable (fun k => 1 / ((B : ℝ) ^ u k - 1)) := by
  have ht := summable_geometric_of_lt_one (t_pos hB).le (t_lt_one hB)
  exact Summable.of_nonneg_of_le (term_nonneg hB u hp) (fun k => (term_bounds hB u hp k).2)
    ((ht.comp_injective hu.injective).div_const (1 - t B))

theorem tail_eq_tsum {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hu : StrictMono u)
    (hp : ∀ i, 0 < u i) (k : ℕ) :
    tail B u k = ∑' i, term B u (i + k) := by
  unfold tail cola term
  rw [← (series_summable hB hu hp).sum_add_tsum_nat_add k, add_sub_cancel_left]

theorem tail_window {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hu : StrictMono u)
    (hp : ∀ i, 0 < u i) (k m : ℕ) :
    tail B u k - ∑ j ∈ Finset.range m, term B u (k + j) = tail B u (k + m) := by
  have hs : Summable (fun i => term B u (i + k)) :=
    (summable_nat_add_iff k).mpr (series_summable hB hu hp)
  rw [tail_eq_tsum hB u hu hp k, tail_eq_tsum hB u hu hp (k + m), ← hs.sum_add_tsum_nat_add m]
  have hs' : (∑ j ∈ Finset.range m, term B u (k + j)) =
      ∑ j ∈ Finset.range m, term B u (j + k) :=
    Finset.sum_congr rfl (fun j _ => by rw [Nat.add_comm k j])
  rw [hs', add_sub_cancel_left]
  simp only [Nat.add_assoc, Nat.add_comm m k]

theorem tail_nonneg {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hu : StrictMono u)
    (hp : ∀ i, 0 < u i) (k : ℕ) : 0 ≤ tail B u k := by
  rw [tail_eq_tsum hB u hu hp k]
  exact tsum_nonneg (fun i => term_nonneg hB u hp (i + k))

/-- El primer término da la cota inferior. La monotonía estricta basta para
mayorar toda la cola por una progresión geométrica. -/
theorem tail_bounds {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hu : StrictMono u)
    (hp : ∀ i, 0 < u i) (k : ℕ) :
    t B ^ u k / 2 ≤ tail B u k ∧ tail B u k ≤ t B ^ u k * ((1 - t B)⁻¹ / (1 - t B)) := by
  constructor
  · have hw := tail_window hB u hu hp k 1
    simp at hw
    exact (term_bounds hB u hp k).1.trans
      (sub_nonneg.mp (hw.symm ▸ tail_nonneg hB u hu hp (k + 1)))
  · have shift (i : ℕ) : u k + i ≤ u (i + k) := by
      induction i with
      | zero => simp
      | succ i ih => exact lt_of_le_of_lt ih (hu (show i + k < i.succ + k by omega))
    have hs : Summable (fun i => term B u (i + k)) :=
      (summable_nat_add_iff k).mpr (series_summable hB hu hp)
    have hg := ((summable_geometric_of_lt_one (t_pos hB).le (t_lt_one hB)).mul_left
      (t B ^ u k)).div_const (1 - t B)
    rw [tail_eq_tsum hB u hu hp k, ← mul_div_assoc,
      ← tsum_geometric_of_lt_one (t_pos hB).le (t_lt_one hB), ← tsum_mul_left, ← tsum_div_const]
    refine hs.tsum_le_tsum (fun i => ?_) hg
    rw [← pow_add]
    exact (term_bounds hB u hp (i + k)).2.trans (div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one (t_pos hB).le (t_lt_one hB).le (shift i))
      (sub_pos.mpr (t_lt_one hB)).le)

theorem tail_scaled {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hu : StrictMono u)
    (hp : ∀ i, 0 < u i) (j : ℕ) :
    ∃ h : H, h ∈ S u hu ∧ h⁻¹ ∈ S u hu ∧ h ≠ 0 ∧
      mk (fun k => tail B u (k + j)) = (mk fun k => t B ^ u (k + j)) * h :=
  scale_bounded u hu _ _ ((1 - t B)⁻¹ / (1 - t B)) (fun _ => pow_pos (t_pos hB) _)
    (fun k => tail_bounds hB u hu hp (k + j))

theorem term_scaled {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hu : StrictMono u)
    (hp : ∀ i, 0 < u i) (j : ℕ) :
    ∃ h : H, h ∈ S u hu ∧
      mk (fun k => term B u (k + j)) = (mk fun k => t B ^ u (k + j)) * h := by
  obtain ⟨h, hh, _, _, he⟩ := scale_bounded u hu (fun k => term B u (k + j))
    (fun k => t B ^ u (k + j)) (1 - t B)⁻¹ (fun _ => pow_pos (t_pos hB) _)
    (fun k => by rw [← div_eq_mul_inv]; exact term_bounds hB u hp (k + j))
  exact ⟨h, hh, he⟩

/-- Identidad geométrica que permite truncar una fila en el anillo de gérmenes. -/
theorem row_eq {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hp : ∀ i, 0 < u i) (j : ℕ) :
    mk (fun k => term B u (k + j)) = (mk fun k => t B ^ u (k + j)) +
      (mk fun k => t B ^ u (k + j)) * mk (fun k => term B u (k + j)) := by
  rw [← map_mul, ← map_add]
  apply congrArg mk
  funext k
  change term B u (k + j) = t B ^ u (k + j) + t B ^ u (k + j) * term B u (k + j)
  have hd := (sub_pos.mpr (t_lt_one hB)).trans_le (denom_ge hB (hp (k + j)))
  have he := (eq_div_iff hd.ne').mp (term_eq hB u hp (k + j))
  rw [mul_comm, sub_mul, one_mul] at he
  exact sub_eq_iff_eq_add.mp he

end
end Kepler.Lambert
