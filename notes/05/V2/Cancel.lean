module

public import Kepler.Taylor
public import V2.Jet

/-! # Separación de los dos órdenes en un cuerpo ordenado -/

@[expose] public section

namespace Kepler.Moving

open Kepler.Fib

variable {K : Type} [Field K]

/-- El resto en un monomio se obtiene por recurrencia sin efectuar divisiones. -/
def restPow : ℕ → K → K → K
  | 0, _, _ => 0
  | j + 1, y, z => y * restPow j y z + (j : K) * z ^ (j - 1)

lemma nat_mem (S : Subring K) (n : ℕ) : (n : K) ∈ S := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact S.add_mem ih S.one_mem

lemma restPow_mem {S : Subring K} {y z : K} (hy : y ∈ S) (hz : z ∈ S) (j : ℕ) :
    restPow j y z ∈ S := by
  induction j with
  | zero => exact S.zero_mem
  | succ j ih =>
    exact S.add_mem (S.mul_mem hy ih) (S.mul_mem (nat_mem S j) (S.pow_mem hz _))

lemma expand_pow (j : ℕ) (y z : K) :
    y ^ j = z ^ j + (y - z) * ((j : K) * z ^ (j - 1)) +
      (y - z) ^ 2 * restPow j y z := by
  induction j with
  | zero => simp [restPow]
  | succ j ih =>
    rw [pow_succ y, ih, restPow, Nat.cast_succ, Nat.add_sub_cancel]
    cases j with
    | zero => simp; ring
    | succ j =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring

theorem expand_aux {S : Subring K} {D B : ℕ}
    (P : Fin (D * B) → Fin (D + 1) → K) (hp : ∀ i j, P i j ∈ S)
    {x y z : K} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    ∃ r ∈ S, evalAux P x y = evalAux P x z +
      (y - z) * evalAux (dy (D := D) (B := B) P) x z + (y - z) ^ 2 * r := by
  refine ⟨∑ i, ∑ j, P i j * x ^ i.val * restPow j.val y z, ?_, ?_⟩
  · refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
    exact S.mul_mem (S.mul_mem (hp i j) (S.pow_mem hx _)) (restPow_mem hy hz _)
  rw [eval_dy_eq]
  simp only [evalAux, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [expand_pow j.val y z]
  ring

/-- Divisibilidad por U ^ n, con cociente en S. -/
def Scaled (S : Subring K) (U : K) (n : ℕ) (x : K) : Prop :=
  ∃ v ∈ S, x = U ^ n * v

/-- El coeficiente principal tiene su inverso en S. -/
def Initial (S : Subring K) (U : K) (n : ℕ) (x : K) : Prop :=
  ∃ a ∈ S, a ≠ 0 ∧ a⁻¹ ∈ S ∧ ∃ v ∈ S, x = U ^ n * (a + U * v)

variable {R S : Subring K} {U x y : K} {i j : ℕ}

lemma Scaled.weaken (hx : Scaled S U i x) (hu : U ∈ S) (hle : j ≤ i) :
    Scaled S U j x := by
  obtain ⟨v, hv, rfl⟩ := hx
  refine ⟨U ^ (i - j) * v, S.mul_mem (S.pow_mem hu _) hv, ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]

lemma Initial.scaled (hx : Initial S U i x) (hu : U ∈ S) : Scaled S U i x := by
  obtain ⟨a, ha, _, _, v, hv, rfl⟩ := hx
  exact ⟨_, S.add_mem ha (S.mul_mem hu hv), rfl⟩

lemma Initial.add_higher (hx : Initial S U i x) (hy : Scaled S U j y)
    (hu : U ∈ S) (hlt : i < j) : Initial S U i (x + y) := by
  obtain ⟨a, ha, h0, hi, v, hv, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy.weaken hu (show i + 1 ≤ j from hlt)
  refine ⟨a, ha, h0, hi, v + t, S.add_mem hv ht, ?_⟩
  rw [pow_succ]
  ring

lemma Initial.shift (hx : Initial S U i x) {c : K}
    (hc : c ∈ S) (hci : c⁻¹ ∈ S) (hc0 : c ≠ 0) (w : ℕ) :
    Initial S U (w + i) (U ^ w * c * x) := by
  obtain ⟨a, ha, h0, hi, v, hv, rfl⟩ := hx
  refine ⟨c * a, S.mul_mem hc ha, mul_ne_zero hc0 h0, ?_, c * v, S.mul_mem hc hv, ?_⟩
  · rw [mul_inv_rev]
    exact S.mul_mem hi hci
  rw [pow_add]
  ring

lemma Initial.ne_zero [LinearOrder K] [IsStrictOrderedRing K]
    (hx : Initial S U i x) (hu : 0 < U) (htiny : ∀ v : K, v ∈ S → |U * v| < 1) :
    x ≠ 0 := by
  obtain ⟨a, _, ha, hi, v, hv, rfl⟩ := hx
  refine mul_ne_zero (pow_ne_zero i hu.ne') ?_
  intro h
  have he : U * (v * a⁻¹) = -1 := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_right h, neg_mul, mul_inv_cancel₀ ha]
  have ht := htiny _ (S.mul_mem hv hi)
  rw [he, abs_neg, abs_one] at ht
  exact lt_irrefl _ ht

lemma eval_mem_subring (p : Polynomial K) (hp : ∀ n, p.coeff n ∈ S) (hx : x ∈ S) :
    p.eval x ∈ S := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  exact S.sum_mem fun i _ => S.mul_mem (hp i) (S.pow_mem hx i)

/-- Extraer el primer término de una evaluación en U ^ b. -/
lemma initial_poly (hrs : R ≤ S) (hinv : ∀ z : K, z ∈ R → z ≠ 0 → z⁻¹ ∈ S)
    (hu : U ∈ S) {b : ℕ} (hb : 0 < b) (p : Polynomial K) (hp : ∀ n, p.coeff n ∈ R)
    (h : p.support.Nonempty) :
    ∃ m ∈ p.support, (∀ i ∈ p.support, m ≤ i) ∧ Initial S U (b * m) (p.eval (U ^ b)) := by
  let m := p.support.min' h
  have hm : m ∈ p.support := Finset.min'_mem _ _
  have hmin : ∀ i ∈ p.support, m ≤ i := fun i hi => Finset.min'_le _ i hi
  have hne := Polynomial.mem_support_iff.mp hm
  refine ⟨m, hm, hmin, p.coeff m, hrs (hp m), hne, hinv _ (hp m) hne,
    ∑ i ∈ p.support.erase m, p.coeff i * U ^ (b * i - (b * m + 1)), ?_, ?_⟩
  · exact S.sum_mem fun i _ => S.mul_mem (hrs (hp i)) (S.pow_mem hu _)
  rw [Polynomial.eval_eq_sum, Polynomial.sum, ← Finset.add_sum_erase _ _ hm, mul_add]
  congr 1
  · rw [← pow_mul, mul_comm]
  rw [← mul_assoc, ← pow_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hl : m < i := lt_of_le_of_ne (hmin i (Finset.mem_of_mem_erase hi))
    (Ne.symm (Finset.ne_of_mem_erase hi))
  have hbi : b * m + 1 ≤ b * i := Nat.mul_lt_mul_of_pos_left hl hb
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hbi, pow_mul]

/-- La derivada de orden j aporta orden w + b * j. Los órdenes de la
sustitución polinómica son múltiplos de b, así que el menor no se cancela. -/
theorem noncancel [LinearOrder K] [IsStrictOrderedRing K]
    (R S : Subring K) (hrs : R ≤ S) (hinv : ∀ x : K, x ∈ R → x ≠ 0 → x⁻¹ ∈ S)
    {U : K} (htiny : ∀ x : K, x ∈ S → |U * x| < 1) (hU : 0 < U) (huS : U ∈ S)
    {b w D B : ℕ} (hb : 0 < b) (hw : 0 < w) (hD : 0 < D) (hB : 0 < B)
    (hnd : ¬ b ∣ w) (hgap : b * (D ^ 2 * B) < w)
    (f : Polynomial K) (hf : ∀ i, f.coeff i ∈ R)
    {Y c : K} (hY : Y - f.eval (U ^ b) = U ^ w * c)
    (hc : c ∈ S) (hci : c⁻¹ ∈ S) (hc0 : c ≠ 0) :
    ∃ P : Fin (D * B) → Fin (D + 1) → K, (∀ i j, P i j ∈ R) ∧
      let z := evalAux P (U ^ b) Y
      z ≠ 0 ∧ ∃ v ∈ S, z = U ^ (b * (D ^ 2 * B)) * v := by
  obtain ⟨P, hP, hvan, r, hr, hne⟩ := integral_jet R hD hB f hf
  let p := composed P f
  let q := composed (dy (D := D) (B := B) P) f
  have hp : ∀ i, p.coeff i ∈ R := composed_mem R P f hP hf
  have hdp : ∀ i j, dy (D := D) (B := B) P i j ∈ R := by
    intro i j
    unfold dy
    split
    · exact R.mul_mem (nat_mem R _) (hP i _)
    · exact R.zero_mem
  have hq : ∀ i, q.coeff i ∈ R := composed_mem R _ f hdp hf
  have hz : f.eval (U ^ b) ∈ S :=
    eval_mem_subring f (fun i => hrs (hf i)) (S.pow_mem huS b)
  have hy : Y ∈ S := by
    rw [sub_eq_iff_eq_add.mp hY]
    exact S.add_mem (S.mul_mem (S.pow_mem huS w) hc) hz
  obtain ⟨t, ht, htay⟩ := expand_aux P (fun i j => hrs (hP i j)) (S.pow_mem huS b) hy hz
  rw [← eval_composed, ← eval_composed, hY, add_assoc] at htay
  -- La suma de la corrección lineal y el resto tiene orden exacto w + b * j.
  have hrq : r ∈ q.support := Polynomial.mem_support_iff.mpr hne
  obtain ⟨j, _, hmin, hj⟩ := initial_poly hrs hinv huS hb q hq ⟨r, hrq⟩
  have hjlt : b * j < w :=
    (Nat.mul_lt_mul_of_pos_left ((hmin r hrq).trans_lt hr) hb).trans hgap
  have hrest : Scaled S U (w + w) ((U ^ w * c) ^ 2 * t) := by
    refine ⟨c ^ 2 * t, S.mul_mem (S.pow_mem hc _) ht, ?_⟩
    rw [pow_add]
    ring
  have hcorr := (hj.shift hc hci hc0 w).add_higher hrest huS (Nat.add_lt_add_left hjlt w)
  have htarget : b * (D ^ 2 * B) ≤ w + b * j := by omega
  refine ⟨P, hP, ?_⟩
  dsimp only
  rw [htay]
  -- Si la sustitución inicial es cero sólo queda la corrección.
  by_cases hps : p.support.Nonempty
  · obtain ⟨m, hm, _, hmlead⟩ := initial_poly hrs hinv huS hb p hp hps
    have hlow : D ^ 2 * B ≤ m := by
      by_contra! hl
      exact (Polynomial.mem_support_iff.mp hm) (hvan m hl)
    have hdiff : b * m ≠ w + b * j := by
      intro heq
      apply hnd
      refine ⟨m - j, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    rcases lt_or_gt_of_ne hdiff with hlt | hgt
    · have h := hmlead.add_higher (hcorr.scaled huS) huS hlt
      exact ⟨h.ne_zero hU htiny, (h.scaled huS).weaken huS (Nat.mul_le_mul_left b hlow)⟩
    · rw [add_comm (Polynomial.eval _ _)]
      have h := hcorr.add_higher (hmlead.scaled huS) huS hgt
      exact ⟨h.ne_zero hU htiny, (h.scaled huS).weaken huS htarget⟩
  · have hz0 : p.eval (U ^ b) = 0 := by
      simp [Polynomial.eval_eq_sum, Polynomial.sum, Finset.not_nonempty_iff_eq_empty.mp hps]
    rw [show (composed P f).eval (U ^ b) = 0 from hz0, zero_add]
    exact ⟨hcorr.ne_zero hU htiny, (hcorr.scaled huS).weaken huS htarget⟩

end Kepler.Moving
