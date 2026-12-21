module
public import AI.Newton
public import AI.Span
public import AI.Limit
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Dimension bound from one approximate bivariate relation

A leading monomial of the relation removes every multiple from the spanning
list, to the original precision. The two residual strips have at most
totalDegree(H) * (d + 1) entries, including possible repetitions.
-/

@[expose] public section
open MvPolynomial Kepler.Moving
namespace SeamAI
noncomputable section

variable {K : Type} [Field K] {S : Subring K} {X x y : K} {N : ℕ}

def strip (x y : K) (a b d : ℕ) : (Fin a × Fin (d+1)) ⊕ (Fin (d+1) × Fin b) → K :=
  Sum.elim (fun t => x ^ t.1.val * y ^ t.2.val) (fun t => x ^ t.1.val * y ^ t.2.val)

theorem strip_mem (hx : x ∈ S) (hy : y ∈ S) (a b d : ℕ) :
    ∀ i, strip x y a b d i ∈ S := by
  rintro (i|i) <;> exact S.mul_mem (S.pow_mem hx _) (S.pow_mem hy _)

theorem strip_card (a b d : ℕ) :
    Fintype.card ((Fin a × Fin (d+1)) ⊕ (Fin (d+1) × Fin b)) = (a+b)*(d+1) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

private def priority (D i j : ℕ) : ℕ := (D+1)*(i+j)+i

private theorem strip_leader (H : MvPolynomial (Fin 2) ℚ) (hne : H ≠ 0) :
    ∃ m ∈ H.support, m 0 + m 1 ≤ H.totalDegree ∧
      ∀ n ∈ H.support.erase m, n 0 + n 1 ≤ m 0 + m 1 ∧
        priority H.totalDegree (n 0) (n 1) < priority H.totalDegree (m 0) (m 1) := by
  have hdeg (m : Fin 2 →₀ ℕ) (hm : m ∈ H.support) : m 0 + m 1 ≤ H.totalDegree := by
    have ht := le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at ht
    exact ht
  obtain ⟨m,hm,hmx⟩ := H.support.exists_max_image
    (fun n => priority H.totalDegree (n 0) (n 1)) (support_nonempty.mpr hne)
  refine ⟨m,hm,hdeg _ hm,?_⟩
  intro n hn
  obtain ⟨hne',hn'⟩ := Finset.mem_erase.mp hn
  have hm' := hdeg _ hm
  have hn'' := hdeg _ hn'
  have hmax := hmx _ hn'
  unfold priority at *
  have hle : n 0 + n 1 ≤ m 0 + m 1 := by
    by_contra! h
    have hc := Nat.mul_le_mul_left (H.totalDegree+1) h
    rw [Nat.mul_succ] at hc
    omega
  refine ⟨hle, lt_of_le_of_ne hmax (fun heq => ?_)⟩
  have hge : m 0 + m 1 ≤ n 0 + n 1 := by
    by_contra! h
    have hc := Nat.mul_le_mul_left (H.totalDegree+1) h
    rw [Nat.mul_succ] at hc
    omega
  rw [le_antisymm hle hge] at heq
  apply hne'
  ext k
  fin_cases k
  · change n 0 = m 0
    omega
  · change n 1 = m 1
    omega

variable [CharZero K]

private theorem strip_eval (x y : K) (H : MvPolynomial (Fin 2) ℚ) :
    aeval ![x,y] H =
      ∑ m ∈ H.support, (H.coeff m : K) * (x ^ m 0 * y ^ m 1) := by
  calc
    _ = aeval ![x,y] (∑ m ∈ H.support, monomial m (H.coeff m)) :=
      congrArg _ (as_sum H)
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
      rfl

/-- Graded reduction works in any additive class stable under rational
multipliers and containing the common precision ideal. -/
theorem strip_reduce_generic (hx : x ∈ S) (hy : y ∈ S)
    (H : MvPolynomial (Fin 2) ℚ) (hne : H ≠ 0)
    (hF : Scaled S X N (aeval ![x,y] H)) (d : ℕ) :
    ∃ a b : ℕ, a + b ≤ H.totalDegree ∧ ∀ P : K → Prop,
      (∀ w, Scaled S X N w → P w) →
      (∀ u v, P u → P v → P (u+v)) →
      (∀ (c : ℚ) w, P w → P ((c:K)*w)) →
      (∀ t, P (strip x y a b d t)) →
      ∀ i j : ℕ, i+j ≤ d → P (x^i * y^j) := by
  obtain ⟨m,hm,hdeg,hl⟩ := strip_leader H hne
  refine ⟨m 0, m 1, hdeg, ?_⟩
  intro P hzero hadd hrat hstrip i j hD
  generalize ht : priority H.totalDegree i j = t
  induction t using Nat.strong_induction_on generalizing i j with
  | ind t ih =>
    by_cases hi : i < m 0
    · exact hstrip (.inl (⟨i, hi⟩, ⟨j, by omega⟩))
    by_cases hj : j < m 1
    · exact hstrip (.inr (⟨i, by omega⟩, ⟨j, hj⟩))
    let a := i - m 0
    let b := j - m 1
    have hai : a + m 0 = i := Nat.sub_add_cancel (by omega)
    have hbj : b + m 1 = j := Nat.sub_add_cancel (by omega)
    let f := fun n : Fin 2 →₀ ℕ => (H.coeff n : K) * (x^(a+n 0) * y^(b+n 1))
    have hsum : P (∑ n ∈ H.support, f n) := by
      have h' := hzero _ (scMul hF (S.mul_mem (S.pow_mem hx a) (S.pow_mem hy b)))
      rw [strip_eval, Finset.sum_mul] at h'
      convert h' using 1
      apply Finset.sum_congr rfl
      intro n _
      unfold f
      rw [pow_add, pow_add]
      ring
    have hrest : P (∑ n ∈ H.support.erase m, f n) := by
      apply Finset.sum_induction _ P hadd (hzero _ (scZero ..))
      intro n hn
      obtain ⟨hs,hw⟩ := hl n hn
      apply hrat
      apply ih (priority H.totalDegree (a+n 0) (b+n 1)) _ _ _ (by omega) rfl
      rw [← ht, ← hai, ← hbj]
      have hshift (i j : ℕ) : priority H.totalDegree (a+i) (b+j) =
          priority H.totalDegree a b + priority H.totalDegree i j := by
        unfold priority
        ring
      rw [hshift, hshift]
      exact Nat.add_lt_add_left hw _
    rw [← Finset.add_sum_erase _ _ hm] at hsum
    have hlead := hadd _ _ hsum (hrat (-1) _ hrest)
    rw [Rat.cast_neg, Rat.cast_one, neg_one_mul, add_neg_cancel_right] at hlead
    have hresult := hrat (H.coeff m)⁻¹ _ hlead
    have hnz : (H.coeff m : K) ≠ 0 := Rat.cast_ne_zero.mpr (mem_support_iff.mp hm)
    unfold f at hresult
    rw [Rat.cast_inv, inv_mul_cancel_left₀ hnz, hai, hbj] at hresult
    exact hresult

theorem strip_reduce_mod (hx : x ∈ S) (hy : y ∈ S)
    (H : MvPolynomial (Fin 2) ℚ) (hne : H ≠ 0)
    (hF : Scaled S X N (aeval ![x,y] H)) (B : Subfield K) (hBS : B.toSubring ≤ S) (d : ℕ) :
    ∃ a b : ℕ, a + b ≤ H.totalDegree ∧
      ∀ i j : ℕ, i+j ≤ d → InSpanMod B S X N (strip x y a b d) (x^i * y^j) := by
  obtain ⟨a,b,hdeg,h⟩ := strip_reduce_generic hx hy H hne hF d
  refine ⟨a,b,hdeg,h _ (fun _ => InSpanMod.of_scaled) (fun _ _ => InSpanMod.add)
    ?_ (fun t => InSpanMod.gen t)⟩
  intro c w hw
  have hh := hw.smul hBS (c : B)
  rw [Subfield.smul_def, smul_eq_mul] at hh
  have he : ((c : B) : K) = (c : K) := map_ratCast B.subtype c
  rwa [he] at hh

theorem strip_reduce (hx : x ∈ S) (hy : y ∈ S)
    (H : MvPolynomial (Fin 2) ℚ) (hne : H ≠ 0)
    (hF : Scaled S X N (aeval ![x,y] H)) (B : Subfield K) (hBS : B.toSubring ≤ S) (d : ℕ) :
    ∃ a b : ℕ, a + b ≤ H.totalDegree ∧
      ∀ i j : ℕ, i+j ≤ d → JetSpan B S X N (strip x y a b d) (x^i * y^j) := by
  obtain ⟨a,b,hdeg,h⟩ := strip_reduce_mod hx hy H hne hF B hBS d
  refine ⟨a,b,hdeg,fun i j hij => InSpanMod.comp (h i j hij) hBS ?_⟩
  intro t
  by_cases hN : 0 < N
  · exact JetSpan.gen t hN
  · have hN' : N = 0 := by omega
    subst N
    exact InSpanMod.of_scaled ⟨_,strip_mem hx hy a b d t,by simp⟩

end
end SeamAI
