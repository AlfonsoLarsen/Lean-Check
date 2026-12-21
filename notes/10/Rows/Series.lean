module
public import Rows.Defs
public import Rows.SeriesBasic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.Positivity

/-! A nonzero off-grid coefficient of the logarithmic derivative gives a nonzero
off-grid coefficient of the quotient itself. All operations take place in a
formal series ring over the coefficient field. -/
@[expose] public section
namespace RowAI
namespace Formal
open PowerSeries
noncomputable section

variable {ι K : Type} [Field K]

private lemma lift_prod (I : Finset ι) (f : ι → Polynomial K) :
    ((∏ i ∈ I, f i : Polynomial K) : PowerSeries K) =
      ∏ i ∈ I, (f i : PowerSeries K) :=
  map_prod (Polynomial.coeToPowerSeries.ringHom (R := K)) f I

private lemma product_formula (w : ℕ) (I : Finset ι)
    (f : ι → Polynomial K) (b : ι → K)
    (hf : ∀ i ∈ I, constantCoeff (f i : PowerSeries K) = 1 ∧
       ld w (f i : PowerSeries K) = b i) :
    constantCoeff ((∏ i ∈ I, f i : Polynomial K) : PowerSeries K) = 1 ∧
    ld w ((∏ i ∈ I, f i : Polynomial K) : PowerSeries K) = ∑ i ∈ I, b i := by
  rw [lift_prod]
  constructor
  · rw [map_prod]
    exact Finset.prod_eq_one fun i hi => (hf i hi).1
  · rw [ld_prod w I _ (fun i hi => (hf i hi).1)]
    exact Finset.sum_congr rfl fun i hi => (hf i hi).2

private lemma binomial_formula {w t n : ℕ} (hw : 0 < w) (ht : 0 < t)
    (hn : 0 < n) (a : K) :
    constantCoeff (linPoly (a^n) (n*t) : PowerSeries K) = 1 ∧
    ld w (linPoly (a^n) (n*t) : PowerSeries K) =
      if t ∣ w then (if n ∣ w/t then (n:K) * t * a^(w/t) else 0) else 0 := by
  rw [linPoly, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
  have hnt := Nat.mul_pos hn ht
  constructor
  · simp [zero_pow hnt.ne']
  rw [ld_binom hw hnt]
  by_cases htw : t ∣ w
  · rw [ite_eq_left htw]
    have hd : n * t ∣ w ↔ n ∣ w / t := by
      calc
        n * t ∣ w ↔ t * n ∣ t * (w / t) := by rw [Nat.mul_div_cancel' htw, Nat.mul_comm t n]
        _ ↔ n ∣ w / t := Nat.mul_dvd_mul_iff_left ht
    by_cases h : n ∣ w / t
    · have he : n * (w / (n*t)) = w / t := by
        rw [Nat.mul_comm n t, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel' h]
      rw [ite_eq_left (hd.mpr h), ite_eq_left h, Nat.cast_mul, ← pow_mul, he]
    · rw [ite_eq_right (mt hd.mp h), ite_eq_right h]
  · have h : ¬ n * t ∣ w := fun hh => htw (dvd_trans (dvd_mul_left t n) hh)
    rw [ite_eq_right h, ite_eq_right htw]

private def pairCoeff (a b : K) (n t k w : ℕ) : K :=
  if t ∣ w then
    if n ∣ w/t then (k:K) * ((n:K) * t * a^(w/t) + (n:K) * t * b^(w/t)) else 0
  else 0

private lemma pair_formula {w t n : ℕ} (hw : 0 < w) (ht : 0 < t)
    (hn : 0 < n) (a b : K) (k : ℕ) :
    constantCoeff (((linPoly (a^n) (n*t) * linPoly (b^n) (n*t))^k :
      Polynomial K) : PowerSeries K) = 1 ∧
    ld w (((linPoly (a^n) (n*t) * linPoly (b^n) (n*t))^k :
      Polynomial K) : PowerSeries K) = pairCoeff a b n t k w := by
  obtain ⟨ha, la⟩ := binomial_formula hw ht hn a
  obtain ⟨hb, lb⟩ := binomial_formula hw ht hn b
  rw [Polynomial.coe_pow, Polynomial.coe_mul]
  constructor
  · rw [map_pow, map_mul, ha, hb, one_mul, one_pow]
  rw [ld_pow w (by rw [map_mul, ha, hb, one_mul]), ld_mul w ha hb, la, lb, pairCoeff]
  split_ifs <;> simp

variable [Fintype ι]

private def pairs (R : Ratio) (s : ι → ℕ) (ν : ι →₀ ℕ) (M : ℕ) (a b : ℕ → K) :
    Polynomial K :=
  ∏ j ∈ Finset.range M, ∏ i,
    (linPoly (a j ^ s i) (s i * tick R M j) *
     linPoly (b j ^ s i) (s i * tick R M j)) ^ ν i

private lemma pairs_formula (R : Ratio) {w : ℕ} (hw : 0 < w) {s : ι → ℕ} (hs : ∀ i, 0 < s i)
    (ν : ι →₀ ℕ) (M : ℕ) (a b : ℕ → K) :
    constantCoeff (pairs R s ν M a b : PowerSeries K) = 1 ∧
    ld w (pairs R s ν M a b : PowerSeries K) =
      ∑ j ∈ Finset.range M, ∑ i, pairCoeff (a j) (b j) (s i) (tick R M j) (ν i) w := by
  unfold pairs
  apply product_formula
  intro j _
  apply product_formula
  intro i _
  exact pair_formula hw (Nat.mul_pos (pow_pos R.ppos _) (pow_pos R.qpos _)) (hs i) (a j) (b j) (ν i)

private lemma den_as_pairs (R : Ratio) (s : ι → ℕ) (ν : ι →₀ ℕ) (M : ℕ) (c : ℕ → K) :
    rowDen R s ν M c = pairs R s ν M c c := by
  simp only [pairs, rowDen, sq]

/-- The quotient of the products corresponding to the two monomials. -/
def ratio (R : Ratio) (α : K) (s : ι → ℕ) (ν μ : ι →₀ ℕ) (M : ℕ) (c : ℕ → K) : PowerSeries K :=
  ((rowNum R α s ν M c * rowDen R s μ M c : Polynomial K) : PowerSeries K) *
    ((rowDen R s ν M c * rowNum R α s μ M c : Polynomial K) : PowerSeries K)⁻¹

lemma ratio_constants (R : Ratio) (α : K) {s : ι → ℕ} (hs : ∀ i, 0 < s i)
    (ν μ : ι →₀ ℕ) (M : ℕ) (c : ℕ → K) :
    constantCoeff ((rowNum R α s ν M c * rowDen R s μ M c : Polynomial K) :
      PowerSeries K) = 1 ∧
    constantCoeff ((rowDen R s ν M c * rowNum R α s μ M c : Polynomial K) :
      PowerSeries K) = 1 := by
  have hn (ρ : ι →₀ ℕ) : constantCoeff (rowNum R α s ρ M c : PowerSeries K) = 1 :=
    (pairs_formula R (show 0 < 1 by decide) hs ρ M (fun j => c j / α) (fun j => α * c j)).1
  have hd (ρ : ι →₀ ℕ) : constantCoeff (rowDen R s ρ M c : PowerSeries K) = 1 := by
    rw [den_as_pairs]
    exact (pairs_formula R (show 0 < 1 by decide) hs ρ M c c).1
  simp only [Polynomial.coe_mul, map_mul, hn, hd, one_mul, and_self]

/-- Each factor at time `j` and row `i` contributes exactly when
`s i * tick R M j` divides the degree. We sum over all such pairs. -/
lemma ld_ratio (R : Ratio) (α : K) {s : ι → ℕ} (hs : ∀ i, 0 < s i)
    (ν μ : ι →₀ ℕ) (M : ℕ) (c : ℕ → K) {w : ℕ} (hw : 0 < w) :
    ld w (ratio R α s ν μ M c) = logSum R α s ν μ M c w := by
  let a := fun j => c j / α
  let b := fun j => α * c j
  obtain ⟨hnν, lnν⟩ := pairs_formula R hw hs ν M a b
  obtain ⟨hnμ, lnμ⟩ := pairs_formula R hw hs μ M a b
  obtain ⟨hdν, ldν⟩ := pairs_formula R hw hs ν M c c
  obtain ⟨hdμ, ldμ⟩ := pairs_formula R hw hs μ M c c
  obtain ⟨hn, hd⟩ := ratio_constants R α hs ν μ M c
  rw [ratio, ld_mul w hn (by rw [constantCoeff_inv, hd, inv_one]), ld_inv w hd,
    Polynomial.coe_mul, Polynomial.coe_mul, den_as_pairs, den_as_pairs]
  change ld w ((pairs R s ν M a b : PowerSeries K) * (pairs R s μ M c c : PowerSeries K)) +
    -ld w ((pairs R s ν M c c : PowerSeries K) * (pairs R s μ M a b : PowerSeries K)) = _
  rw [ld_mul w hnν hdμ, ld_mul w hdν hnμ, lnν, ldμ, ldν, lnμ, ← sub_eq_add_neg,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, logSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  by_cases ht : tick R M j ∣ w
  · rw [ite_eq_left ht]
    simp only [logWeight, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : s i ∣ w / tick R M j
    · simp only [pairCoeff, ht, hi, ↓reduceIte, a, b, div_pow, mul_pow]
      simp only [div_eq_mul_inv]
      ring
    · simp [pairCoeff, ht, hi]
  · simp [pairCoeff, ht]

/-- Clearing the denominator preserves the truncation modulo `X ^ N`. -/
lemma poly_jet {N : ℕ} (A B : Polynomial K)
    (hB : constantCoeff (B : PowerSeries K) = 1) :
    Polynomial.X ^ N ∣
      A - trunc N ((A : PowerSeries K) * (B : PowerSeries K)⁻¹) * B := by
  let f := (A : PowerSeries K) * (B : PowerSeries K)⁻¹
  have h : (X : PowerSeries K)^N ∣ f - (trunc N f : PowerSeries K) := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro n hn
    rw [map_sub, coeff_coe_trunc_of_lt hn, sub_self]
  have h' := dvd_mul_of_dvd_left h (B : PowerSeries K)
  have hcancel : f * (B : PowerSeries K) = (A : PowerSeries K) := by
    unfold f
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [hB]; exact one_ne_zero), mul_one]
  rw [sub_mul, hcancel] at h'
  apply Polynomial.X_pow_dvd_iff.mpr
  intro d hd
  rw [← Polynomial.coeff_coe, Polynomial.coe_sub, Polynomial.coe_mul]
  exact PowerSeries.X_pow_dvd_iff.mp h' d hd

end
end Formal

open Formal PowerSeries in
/-- The jet of the quotient detects coefficients outside multiples of `R.q ^ M`.
The witness for the quotient may occur earlier than the witness for `logSum`. -/
theorem row_series (R : Ratio) {ι K : Type} [Fintype ι] [Field K] [CharZero K]
    {α : K} (_ha : α ≠ 0) (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (ν μ : ι →₀ ℕ) (M : ℕ) (c : ℕ → K) :
    ∃ P : Polynomial K, P.coeff 0 = 1 ∧
      Polynomial.X^(R.p^M) ∣
        (rowNum R α s ν M c * rowDen R s μ M c - P * (rowDen R s ν M c * rowNum R α s μ M c)) ∧
      ((∃ w, w < R.p^M ∧ ¬R.q^M ∣ w ∧ logSum R α s ν μ M c w ≠ 0) →
        ∃ w, w < R.p^M ∧ ¬R.q^M ∣ w ∧ P.coeff w ≠ 0) ∧
      (ν = μ → P = 1) := by
  obtain ⟨hn, hd⟩ := ratio_constants R α hs ν μ M c
  have hM : 0 < R.p^M := pow_pos R.ppos _
  refine ⟨trunc (R.p^M) (ratio R α s ν μ M c), ?_, poly_jet (N := R.p^M) _ _ hd, ?_, ?_⟩
  · rw [coeff_trunc, ite_eq_left hM, coeff_zero_eq_constantCoeff_apply,
      ratio, map_mul, constantCoeff_inv, hn, hd, inv_one, one_mul]
  · rintro ⟨w, hw, hnd, hlog⟩
    have hw0 : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; exact hnd (dvd_zero _))
    by_contra h
    have hg : ∀ v < R.p^M, ¬R.q^M ∣ v → coeff v (ratio R α s ν μ M c) = 0 := by
      intro v hv hnv
      by_contra hz
      exact h ⟨v, hv, hnv, by rw [coeff_trunc, ite_eq_left hv]; exact hz⟩
    apply hlog
    rw [← ld_ratio R α hs ν μ M c hw0]
    exact ld_support hg w hw hnd
  · intro heq
    subst μ
    have h1 : ratio R α s ν ν M c = 1 := by
      rw [ratio, mul_comm (rowDen R s ν M c) (rowNum R α s ν M c)]
      exact PowerSeries.mul_inv_cancel _ (by rw [hn]; exact one_ne_zero)
    rw [h1]
    obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    rw [he]
    exact trunc_one n
end RowAI
