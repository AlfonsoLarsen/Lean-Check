module

public import V2.Cancel

/-! # Separación del primer coeficiente no nulo fuera de la red -/

@[expose] public section

namespace Seam
open Kepler.Moving

variable {K : Type} [Field K]

/-- Agrupar todas las representaciones de un mismo peso antes de elegir el menor. -/
theorem coeff_by_weight (I : Finset (ℕ × ℕ)) (weight : ℕ × ℕ → ℕ)
    (c : ℕ × ℕ → K) (n : ℕ) :
    (∑ p ∈ I, Polynomial.monomial (weight p) (c p)).coeff n =
      ∑ p ∈ I.filter (fun p => weight p = n), c p := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases h : weight p = n
  · simp only [h]
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- La parte sobre la red es un polinomio en U^B. Las fibras restantes
se suman antes de tomar el término inicial, permitiendo cancelaciones. -/
theorem isolate (R S : Subring K) (hrs : R ≤ S)
    (hinv : ∀ x : K, x ∈ R → x ≠ 0 → x⁻¹ ∈ S)
    {U : K} (hu : U ∈ S) (I : Finset (ℕ × ℕ)) (weight : ℕ × ℕ → ℕ)
    (c : ℕ × ℕ → K) (hc : ∀ p, c p ∈ R)
    {B N W : ℕ} (hB : 0 < B)
    (hgap : ∀ p ∈ I, ¬ B ∣ weight p → N < weight p)
    (hnd : ¬ B ∣ W)
    (hne : ∑ p ∈ I.filter (fun p => weight p = W), c p ≠ 0)
    {Y : K} (hrem : Scaled S U (W+1) (Y - ∑ p ∈ I, (U ^ weight p * c p))) :
    ∃ w : ℕ, ¬ B ∣ w ∧ N < w ∧ ∃ f : Polynomial K, (∀ i, f.coeff i ∈ R) ∧
      Initial S U w (Y - f.eval (U ^ B)) := by
  let J := I.filter (fun p => B ∣ weight p)
  let T := I.filter (fun p => ¬ B ∣ weight p)
  let f := ∑ p ∈ J, Polynomial.monomial (weight p / B) (c p)
  let g := ∑ p ∈ T, Polynomial.monomial (weight p) (c p)
  have hf (i : ℕ) : f.coeff i ∈ R := by
    unfold f
    rw [coeff_by_weight J (fun p => weight p / B)]
    exact R.sum_mem fun p _ => hc p
  have hg (i : ℕ) : g.coeff i ∈ R := by
    unfold g
    rw [coeff_by_weight]
    exact R.sum_mem fun p _ => hc p
  have hW : W ∈ g.support := by
    rw [Polynomial.mem_support_iff]
    unfold g T
    rw [coeff_by_weight, Finset.filter_filter]
    have eq : I.filter (fun p => ¬ B ∣ weight p ∧ weight p = W) =
        I.filter (fun p => weight p = W) := by
      apply Finset.filter_congr
      intro p _
      exact ⟨And.right, fun hp => ⟨by rwa [hp], hp⟩⟩
    rwa [eq]
  obtain ⟨w,hw,hle,hinit⟩ :=
    initial_poly hrs hinv hu (b := 1) Nat.one_pos g hg ⟨W,hW⟩
  rw [one_mul, pow_one] at hinit
  have hwn := Polynomial.mem_support_iff.mp hw
  unfold g at hwn
  rw [coeff_by_weight] at hwn
  obtain ⟨p,hp,-⟩ := Finset.exists_ne_zero_of_sum_ne_zero hwn
  obtain ⟨hpT,hpw⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpI,hpB⟩ := Finset.mem_filter.mp hpT
  refine ⟨w, by rwa [← hpw], by rw [← hpw]; exact hgap p hpI hpB, f, hf, ?_⟩
  have hsum : f.eval (U^B) + g.eval U = ∑ p ∈ I, U ^ weight p * c p := by
    unfold f g J T
    rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum,
      ← Finset.sum_filter_add_sum_filter_not I (fun p => B ∣ weight p)]
    congr 1
    · apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨q,hq⟩ := (Finset.mem_filter.mp hp).2
      rw [Polynomial.eval_monomial, hq, Nat.mul_div_cancel_left q hB, ← pow_mul, mul_comm]
    · apply Finset.sum_congr rfl
      intro p _
      rw [Polynomial.eval_monomial, mul_comm]
  have hfinal := hinit.add_higher hrem hu (Nat.lt_succ_of_le (hle W hW))
  rw [← hsum, show g.eval U + (Y - (f.eval (U^B) + g.eval U)) =
      Y - f.eval (U^B) by ring] at hfinal
  exact hfinal

end Seam
