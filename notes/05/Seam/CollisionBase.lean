module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Ring

/-! Arithmetic separation of the Taylor rectangle. -/

@[expose] public section

namespace Seam

/-- Growth comparison after clearing the denominator of the ratio. -/
private theorem exists_pow_dominates {a b t : ℕ} (hab : b < a) (hb : 0 < b)
    (ht : 0 < t) : ∃ N : ℕ, 0 < N ∧ t * b^N < a^N := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hr : (1:ℝ) < a / (b:ℝ) := (one_lt_div hb').mpr (by exact_mod_cast hab)
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (t:ℝ) hr
  rw [div_pow, lt_div_iff₀ (pow_pos hb' N)] at hN
  have hh : t * b^N < a^N := by exact_mod_cast hN
  refine ⟨N, ?_, hh⟩
  cases N with
  | zero => simp at hh; omega
  | succ => omega

/-- Place the first allowed non-lattice scale above the auxiliary order, and
ensure a nonempty off-lattice class occurs strictly below both cutoffs. -/
theorem choose_window {a b : ℕ} (hab : b < a) (hb : 2 ≤ b) (hc : a.Coprime b)
    {D v : ℕ} (hD : 0 < D) (hv : 0 < v) :
    ∃ L J j d : ℕ, L < J ∧ j < J ∧ v < d ∧
      b^(J-L) * (D^2 * b^L) < a^(L+1)*b^(J-(L+1)) ∧
      ¬ b^(J-L) ∣ v * (a^j * b^(J-j)) ∧
      v*(a^j*b^(J-j)) < a^J ∧ v*(a^j*b^(J-j)) < d*b^J := by
  have hb0 : 0 < b := by omega
  have ha0 : 0 < a := by omega
  obtain ⟨N,hN,hND⟩ := exists_pow_dominates hab hb0 (pow_pos hD 2)
  obtain ⟨M,hM,hMv⟩ := exists_pow_dominates hab hb0 hv
  let L := N - 1
  let j := L + v
  let J := j + M
  let w := v*(a^j*b^(J-j))
  have hLj : L < j := by unfold j; omega
  have hjJ : j < J := by unfold J; omega
  have hLN : L+1 = N := by unfold L; omega
  refine ⟨L,J,j,w+v+1,by omega,hjJ,by omega,?_,?_,?_,?_⟩
  · calc
      b^(J-L) * (D^2 * b^L) = D^2 * (b^(J-L) * b^L) := by ring
      _ = D^2 * b^J := by rw [Nat.pow_sub_mul_pow b (show L ≤ J by omega)]
      _ = D^2 * b^N * b^(J-N) := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (show N ≤ J by omega)]
      _ < a^N * b^(J-N) := Nat.mul_lt_mul_of_pos_right hND (pow_pos hb0 _)
      _ = a^(L+1)*b^(J-(L+1)) := by rw [hLN]
  · intro h
    have hsh : J-L = v+(J-j) := by unfold j at *; omega
    rw [hsh, pow_add, ← mul_assoc] at h
    have h1 := Nat.dvd_of_mul_dvd_mul_right (pow_pos hb0 (J-j)) h
    have h2 := (hc.symm.pow v j).dvd_of_dvd_mul_right h1
    exact (Nat.lt_pow_self (n := v) (a := b) hb).not_ge (Nat.le_of_dvd hv h2)
  · have hJM : J-j = M := by unfold J; omega
    calc
      v*(a^j*b^(J-j)) = a^j * (v*b^M) := by rw [hJM]; ring
      _ < a^j * a^M := Nat.mul_lt_mul_of_pos_left hMv (pow_pos ha0 j)
      _ = a^J := (pow_add a j M).symm
  · exact lt_of_lt_of_le (show w < w + v + 1 by omega)
      (Nat.le_mul_of_pos_right _ (pow_pos hb0 J))

/-- Any off-lattice contribution starts after the retained window. -/
theorem early_weight {a b L J i j : ℕ} (hab : b < a) (_hb : 2 ≤ b) (hL : L < J)
    (hi : 0 < i) (hj : j ≤ J) (hnd : ¬ b^(J-L) ∣ i * (a^j * b^(J-j))) :
    a^(L+1)*b^(J-(L+1)) ≤ i*(a^j*b^(J-j)) := by
  have hLj : L+1 ≤ j := by
    by_contra h
    apply hnd
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (Nat.pow_dvd_pow b (show J-L ≤ J-j by omega)) _) _
  calc
    a^(L+1)*b^(J-(L+1)) = a^(L+1) * (b^(j-(L+1)) * b^(J-j)) := by
      rw [← pow_add, show j-(L+1)+(J-j) = J-(L+1) by omega]
    _ ≤ a^(L+1) * (a^(j-(L+1)) * b^(J-j)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab.le _))
    _ = a^j*b^(J-j) := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hLj]
    _ ≤ i*(a^j*b^(J-j)) := Nat.le_mul_of_pos_left _ hi

/-- For a leading linear coefficient, the selected class is a singleton.
This remains true when all later Taylor coefficients vary with the row. -/
theorem choose_sign_window {a b : ℕ} (hab : b < a) (hb : 2 ≤ b) (hc : a.Coprime b)
    {D : ℕ} (hD : 0 < D) :
    ∃ L J j d : ℕ, L < J ∧ j < J ∧ 1 < d ∧
      b^(J-L) * (D^2 * b^L) < a^(L+1)*b^(J-(L+1)) ∧
      ¬ b^(J-L) ∣ 1 * (a^j * b^(J-j)) ∧
      1*(a^j*b^(J-j)) < a^J ∧ 1*(a^j*b^(J-j)) < d*b^J ∧
      (∀ p : ℕ × ℕ, p.1 < J →
        p.2 * (a^p.1 * b^(J-p.1)) = 1*(a^j*b^(J-j)) → p = (j,1)) := by
  obtain ⟨L,J,j,d,hL,hj,hd,hg,hnd,ha,hb'⟩ := choose_window hab hb hc hD Nat.one_pos
  refine ⟨L,J,j,d,hL,hj,hd,hg,hnd,ha,hb',?_⟩
  rintro ⟨k,i⟩ hk he
  change k < J at hk
  change i * (a^k * b^(J-k)) = 1 * (a^j * b^(J-j)) at he
  have he' : i * (a^k * b^(J-k)) = a^j * b^(J-j) := by rw [he, one_mul]
  have hk1 : k ≤ j := by
    apply (Nat.pow_dvd_pow_iff_le_right (show 1 < a by omega)).mp
    apply (hc.pow k (J-j)).dvd_of_dvd_mul_right
    rw [← he']
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hk2 : J-k ≤ J-j := by
    apply (Nat.pow_dvd_pow_iff_le_right (show 1 < b by omega)).mp
    apply (hc.symm.pow (J-k) j).dvd_of_dvd_mul_left
    rw [← he']
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hkj : k = j := by omega
  subst k
  have hpos : 0 < a^j * b^(J-j) :=
    Nat.mul_pos (pow_pos (show 0 < a by omega) _) (pow_pos (show 0 < b by omega) _)
  exact Prod.ext rfl (Nat.mul_right_cancel hpos he)

end Seam
