module
public import Rows.CollisionVander
public import Rows.Defs

/-! A dyadic selector for triples of exponents with different weights. -/
@[expose] public section
namespace RowAI
namespace Collision
noncomputable section
variable {K : Type} [Field K] [CharZero K]

def select (K : Type) [Field K] (M w j n : ℕ) : K :=
  if 2*w ∣ n * 2^(M-j) * 3^M then 1 else 0

lemma scaled_mul {M j k w d : ℕ} (hj : j ≤ k) (hk : k ≤ M)
    (hw : d * tick M k = w) (v : ℕ) :
    d * v * 2^(M-j) * 3^M =
    (v * 2^(k-j) * 3^(M-k)) * w := by
  rw [← hw, tick, show M - j = (M - k) + (k-j) by omega, pow_add,
    show (3:ℕ)^M = 3^k * 3^(M-k) by rw [← pow_add,Nat.add_sub_of_le hk]]
  ring

omit [CharZero K] in
lemma select_zero {M w j k d : ℕ} (hj : j < k) (hk : k ≤ M)
    (hw : d * tick M k = w) (v : ℕ) :
    select K M w j (d*v) = 1 := by
  rw [select,scaled_mul hj.le hk hw]
  apply ite_eq_left
  apply Nat.mul_dvd_mul_right
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) v) _

omit [CharZero K] in
lemma select_diag {M w j d : ℕ} (hj : j ≤ M) (hw : d * tick M j = w)
    (hw0 : 0 < w) (v : ℕ) :
    select K M w j (d*v) = if 2 ∣ v then 1 else 0 := by
  have hc : Nat.Coprime 2 (3^(M-j)) := Nat.Coprime.pow_right _ (by decide)
  rw [select,scaled_mul le_rfl hj hw, Nat.sub_self, pow_zero, mul_one]
  simp only [mul_dvd_mul_iff_right hw0.ne',hc.dvd_mul_right]

def triExp (d v : ℕ) (b : Fin 3) : ℕ := d * (v + b.val - 1)
def triCoeff (c : K) (b : Fin 3) : K := if b = 1 then -2*c else c

lemma diag_ne {M w j d v : ℕ} (hj : j ≤ M) (hw : d * tick M j = w)
    (hw0 : 0 < w) (hv : 1 ≤ v) {a : K} (ha : a ≠ 0) :
    (∑ b : Fin 3, triCoeff a b * select K M w j (triExp d v b)) ≠ 0 := by
  rw [Fin.sum_univ_three]
  simp only [triExp, triCoeff, select_diag hj hw hw0]
  norm_num
  by_cases ht : 2 ∣ v
  · rw [ite_eq_right (show ¬2 ∣ v-1 by omega),ite_eq_left ht,ite_eq_right (show ¬2 ∣ v+1 by omega)]
    simp [ha]
  · rw [ite_eq_left (show 2 ∣ v-1 by omega),ite_eq_right ht,ite_eq_left (show 2 ∣ v+1 by omega)]
    simp [← two_mul,ha]

lemma detect {M w : ℕ} (hw : 0 < w)
    (d v : ℕ → ℕ) (hv : ∀ j, 1 ≤ v j) (c : ℕ → K)
    (hd : ∀ j, j < M → c j ≠ 0 → d j * tick M j = w)
    (hc : ∃ j, j < M ∧ c j ≠ 0) :
    ∃ φ : ℕ → K, (∑ p ∈ Finset.range M ×ˢ (Finset.univ : Finset (Fin 3)),
      triCoeff (c p.1) p.2 * φ (triExp (d p.1) (v p.1) p.2)) ≠ 0 := by
  classical
  obtain ⟨j,hj⟩ := Nat.find_spec (show ∃ j, j < M ∧ c j ≠ 0 from hc)
  let k := Nat.find hc
  have hk : k < M := j
  have hn : c k ≠ 0 := hj
  refine ⟨select K M w k, ?_⟩
  rw [Finset.sum_product,Finset.sum_eq_single k]
  · exact diag_ne hk.le (hd k hk hn) hw (hv k) hn
  · intro i hi hine
    have hi' := Finset.mem_range.mp hi
    by_cases hc0 : c i = 0
    · simp [triCoeff,hc0]
    have hki : k < i := lt_of_le_of_ne (Nat.find_min' hc ⟨hi',hc0⟩) (Ne.symm hine)
    rw [Fin.sum_univ_three]
    simp only [triExp,select_zero hki hi'.le (hd i hi' hc0),triCoeff]
    norm_num
    ring
  · exact fun h => False.elim (h (Finset.mem_range.mpr hk))

end
end Collision
end RowAI
