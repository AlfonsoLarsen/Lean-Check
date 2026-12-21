module
public import Rows.CollisionVander
public import Rows.Defs

/-! A residue selector for triples with different weights. The offset places the
central exponent of the first nonzero triple in the selected class. -/
@[expose] public section
namespace RowAI
namespace Collision
noncomputable section
variable {K : Type} [Field K] [CharZero K]

def select (R : Ratio) (K : Type) [Field K] (M w j v n : ℕ) : K :=
  if R.q*w ∣ n * R.q^(M-j) * R.p^M + ((R.q-1)*v*R.p^(M-j))*w then 1 else 0

lemma scaled_mul (R : Ratio) {M j k w d : ℕ} (hj : j ≤ k) (hk : k ≤ M)
    (hw : d * tick R M k = w) (v : ℕ) :
    d * v * R.q^(M-j) * R.p^M =
    (v * R.q^(k-j) * R.p^(M-k)) * w := by
  rw [← hw, tick, show M - j = (M - k) + (k-j) by omega, pow_add,
    show R.p^M = R.p^k * R.p^(M-k) by rw [← pow_add,Nat.add_sub_of_le hk]]
  ring

omit [CharZero K] in
lemma select_later (R : Ratio) {M w j k d : ℕ} (hj : j < k) (hk : k ≤ M)
    (hw : d * tick R M k = w) (v x : ℕ) :
    select R K M w j v (d*x) = select R K M w j v 0 := by
  have hd : R.q*w ∣ (x * R.q^(k-j) * R.p^(M-k)) * w := by
    apply Nat.mul_dvd_mul_right
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self R.q (by omega)) x) _
  simp only [select, scaled_mul R hj.le hk hw, Nat.dvd_add_right hd, zero_mul, zero_add]

omit [CharZero K] in
lemma select_diag (R : Ratio) {M w j d : ℕ} (hj : j ≤ M) (hw : d * tick R M j = w)
    (hw0 : 0 < w) (v x : ℕ) :
    select R K M w j v (d*x) = if R.q ∣ x + (R.q-1)*v then 1 else 0 := by
  have hc := R.cop.pow_right (M-j)
  rw [select,scaled_mul R le_rfl hj hw, Nat.sub_self, pow_zero, mul_one,
    ← Nat.add_mul, ← Nat.add_mul]
  simp only [mul_dvd_mul_iff_right hw0.ne',hc.dvd_mul_right]

def triExp (d v : ℕ) (b : Fin 3) : ℕ := d * (v + b.val - 1)
def triCoeff (c : K) (b : Fin 3) : K := if b = 1 then -2*c else c

lemma diag_ne (R : Ratio) {M w j d v : ℕ} (hj : j ≤ M) (hw : d * tick R M j = w)
    (hw0 : 0 < w) (hv : 1 ≤ v) {a : K} (ha : a ≠ 0) :
    (∑ b : Fin 3, triCoeff a b * select R K M w j v (triExp d v b)) ≠ 0 := by
  have hq := R.hq
  have hno : ¬ R.q ∣ 1 := fun h => hq.ne' (Nat.dvd_one.mp h)
  have hd : R.q ∣ v + (R.q-1)*v := by
    rw [show v + (R.q-1)*v = (1+(R.q-1))*v by ring, show 1+(R.q-1) = R.q by omega]
    exact dvd_mul_right _ _
  have hl : ¬ R.q ∣ v-1 + (R.q-1)*v := by
    intro h
    apply hno
    exact (Nat.dvd_add_right h).mp (by rw [show v-1+(R.q-1)*v+1=v+(R.q-1)*v by omega]; exact hd)
  have hr : ¬ R.q ∣ v+1 + (R.q-1)*v := by
    rw [show v+1+(R.q-1)*v=v+(R.q-1)*v+1 by omega,Nat.dvd_add_right hd]
    exact hno
  rw [Fin.sum_univ_three]
  simp only [triExp, triCoeff, select_diag R hj hw hw0]
  norm_num
  rw [ite_eq_right hl,ite_eq_left hd,ite_eq_right hr]
  simp [ha]

lemma detect (R : Ratio) {M w : ℕ} (hw : 0 < w)
    (d v : ℕ → ℕ) (hv : ∀ j, 1 ≤ v j) (c : ℕ → K)
    (hd : ∀ j, j < M → c j ≠ 0 → d j * tick R M j = w)
    (hc : ∃ j, j < M ∧ c j ≠ 0) :
    ∃ φ : ℕ → K, (∑ p ∈ Finset.range M ×ˢ (Finset.univ : Finset (Fin 3)),
      triCoeff (c p.1) p.2 * φ (triExp (d p.1) (v p.1) p.2)) ≠ 0 := by
  classical
  obtain ⟨j,hj⟩ := Nat.find_spec (show ∃ j, j < M ∧ c j ≠ 0 from hc)
  let k := Nat.find hc
  have hk : k < M := j
  have hn : c k ≠ 0 := hj
  refine ⟨select R K M w k (v k), ?_⟩
  rw [Finset.sum_product,Finset.sum_eq_single k]
  · exact diag_ne R hk.le (hd k hk hn) hw (hv k) hn
  · intro i hi hine
    have hi' := Finset.mem_range.mp hi
    by_cases hc0 : c i = 0
    · simp [triCoeff,hc0]
    have hki : k < i := lt_of_le_of_ne (Nat.find_min' hc ⟨hi',hc0⟩) (Ne.symm hine)
    rw [Fin.sum_univ_three]
    simp only [triExp,select_later R hki hi'.le (hd i hi' hc0),triCoeff]
    norm_num
    ring
  · exact fun h => False.elim (h (Finset.mem_range.mpr hk))

end
end Collision
end RowAI
