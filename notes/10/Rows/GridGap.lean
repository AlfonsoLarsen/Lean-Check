module
public import AI.Obstruction
public import AI.Newton
@[expose] public section
open Kepler.Moving Star SeamAI
namespace RowAI

/-- A power off the grid cannot be matched to one higher order by a rational
function of the grid variable with coefficients in the small field. -/
theorem grid_gap {K : Type} [Field K] {S : Subring K} {R : Subfield K} {t : K} {d w : ℕ}
    (hrs : R.toSubring ≤ S) (ht0 : t ≠ 0) (ht : t ∈ S) (hst : Stable S t)
    (htiny : ∀ v ∈ S, t*v ≠ -1) (hd : 0 < d) (hw : ¬ d ∣ w) (c : K)
    (hc : c ∈ Subfield.closure ((R : Set K) ∪ {t^d})) :
    ¬ Scaled S t (w+1) (t^w - c) := by
  intro h
  have hi : Initial S t w (t^w) :=
    ⟨1, S.one_mem, one_ne_zero, by simp, 0, S.zero_mem, by simp⟩
  have hci := hi.add_higher (scNeg h) ht (Nat.lt_succ_self w)
  rw [neg_sub, add_sub_cancel] at hci
  obtain ⟨i, j, hij⟩ := initial_baseField hrs ht0 ht hst hd c hc
    (Seam.initial_ne_zero hci ht0 htiny)
  have hs := hci.shift S.one_mem (by simp) one_ne_zero (d*j)
  rw [mul_one] at hs
  have hlt {a b : ℕ} {x : K} (ha : Initial S t a x) (hb : Initial S t b x) : ¬ a < b :=
    fun hab => Seam.initial_ne_zero (ha.add_higher (scNeg (hb.scaled ht)) ht hab)
      ht0 htiny (add_neg_cancel x)
  have he : d*j + w = d*i := le_antisymm (not_lt.mp (hlt hij hs)) (not_lt.mp (hlt hs hij))
  exact hw ⟨i-j, by rw [Nat.mul_sub, ← he, Nat.add_sub_cancel_left]⟩

end RowAI
