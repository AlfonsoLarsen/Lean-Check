module
public import PolySeam.Theorem
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

/-! # A canonical sequence for every attainable degree and leading coefficient -/

noncomputable section
namespace PolySeam

/-- The positive numerator `m` parametrizes the leading coefficient `m/d!`. -/
structure CanonicalIndex where
  d : ℕ
  m : ℕ
  hd : 0 < d
  hm : 0 < m

namespace CanonicalIndex

/-- Use ordinary powers at leading coefficient one, and scaled simplex numbers
at every other coefficient. The linear case is included only once. -/
def values (i : CanonicalIndex) (n : ℕ) : ℤ :=
  if i.m = i.d.factorial then (n : ℤ) ^ i.d
  else (i.m : ℤ) * ((n + i.d - 1).choose i.d : ℤ)

/-- The representative with leading coefficient one is the power sequence. -/
theorem values_power (d : ℕ) (hd : 0 < d) (n : ℕ) :
    values ⟨d, d.factorial, hd, Nat.factorial_pos d⟩ n = (n : ℤ) ^ d := by
  simp [values]

/-- The first representative in a degree gives its simplex numbers. -/
theorem values_simplex (d : ℕ) (hd : 0 < d) (n : ℕ) :
    values ⟨d, 1, hd, Nat.zero_lt_one⟩ n = ((n + d - 1).choose d : ℤ) := by
  rcases eq_or_lt_of_le (show 1 ≤ d from hd) with rfl | h
  · simp [values]
  · have hf : 1 < d.factorial := by
      simpa using (Nat.factorial_lt (m := d) (n := 1) Nat.zero_lt_one).mpr h
    simp [values, hf.ne]

theorem pos (i : CanonicalIndex) (n : ℕ) (hn : 0 < n) : 0 < i.values n := by
  unfold values
  split
  · exact pow_pos (by exact_mod_cast hn) _
  · exact mul_pos (by exact_mod_cast i.hm) (by exact_mod_cast
      (Nat.choose_pos (n := n + i.d - 1) (k := i.d) (by omega)))

open Polynomial

def rising : ℕ → Polynomial ℚ
  | 0 => 1
  | d + 1 => (X + C (d : ℚ)) * rising d

private theorem rising_lc (d : ℕ) : (rising d).leadingCoeff = 1 := by
  induction d with
  | zero => simp [rising]
  | succ d ih => rw [rising, leadingCoeff_mul, leadingCoeff_X_add_C, ih, one_mul]

private theorem rising_degree (d : ℕ) : (rising d).natDegree = d := by
  induction d with
  | zero => simp [rising]
  | succ d ih =>
    have h₁ : (X + C (d : ℚ) : Polynomial ℚ) ≠ 0 :=
      leadingCoeff_ne_zero.mp (by rw [leadingCoeff_X_add_C]; exact one_ne_zero)
    have h₂ : rising d ≠ 0 :=
      leadingCoeff_ne_zero.mp (by rw [rising_lc]; exact one_ne_zero)
    rw [rising, natDegree_mul h₁ h₂, natDegree_X_add_C, ih, Nat.add_comm]

private theorem rising_eval (d n : ℕ) : (rising d).eval (n : ℚ) = (n.ascFactorial d : ℚ) := by
  induction d with
  | zero => simp [rising]
  | succ d ih =>
    rw [rising, eval_mul, eval_add, eval_X, eval_C, ih, Nat.ascFactorial_succ,
      Nat.cast_mul, Nat.cast_add]

def poly (i : CanonicalIndex) : Polynomial ℚ :=
  if i.m = i.d.factorial then X ^ i.d else C ((i.m : ℚ) / i.d.factorial) * rising i.d

theorem poly_degree (i : CanonicalIndex) : i.poly.natDegree = i.d := by
  unfold poly
  split
  · exact natDegree_X_pow _
  · have hh := i.hm
    rw [natDegree_C_mul (by positivity), rising_degree]

theorem poly_lc (i : CanonicalIndex) :
    i.poly.leadingCoeff = (i.m : ℚ) / i.d.factorial := by
  unfold poly
  split
  · rename_i h
    rw [leadingCoeff_X_pow, h, div_self (by positivity)]
  · rw [leadingCoeff_mul, leadingCoeff_C, rising_lc, mul_one]

theorem poly_eval (i : CanonicalIndex) (n : ℕ) : (i.values n : ℚ) = i.poly.eval (n : ℚ) := by
  unfold values poly
  split
  · rw [Int.cast_pow, Int.cast_natCast, eval_pow, eval_X]
  · rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, eval_mul, eval_C, rising_eval,
      Nat.ascFactorial_eq_factorial_mul_choose', Nat.cast_mul]
    have h : (i.d.factorial : ℚ) ≠ 0 := by positivity
    field_simp

theorem signature_injective :
    Function.Injective (fun i : CanonicalIndex => (i.poly.natDegree, i.poly.leadingCoeff)) := by
  rintro ⟨d, m, hd, hm⟩ ⟨e, n, he, hn⟩ h
  simp only [poly_degree, poly_lc, Prod.mk.injEq] at h
  obtain ⟨rfl, heq⟩ := h
  have : m = n := by
    exact_mod_cast (div_left_inj₀ (by positivity : (d.factorial : ℚ) ≠ 0)).mp heq
  subst n
  rfl

/-- The degree and leading coefficient of any positive integer-valued polynomial
occur in the section. The top difference at one is its positive integer index. -/
theorem signature_surjective (P : Polynomial ℚ) (hd : 0 < P.natDegree)
    (Q : ℕ → ℤ) (hQ : ∀ n : ℕ, 0 < n → (Q n : ℚ) = P.eval (n : ℚ))
    (hpos : ∀ n : ℕ, 0 < n → 0 < Q n) :
    ∃ i : CanonicalIndex, i.poly.natDegree = P.natDegree ∧
      i.poly.leadingCoeff = P.leadingCoeff := by
  have hc := polynomial_leadingCoeff_pos P hd Q hQ hpos
  have hx (v n : ℕ) (hn : 0 < n) :
      (fdiff v Q n : ℚ) = (fwdDiff (1 : ℚ))^[v] P.eval (n : ℚ) := by
    induction v generalizing n with
    | zero => exact hQ n hn
    | succ v ih =>
      rw [fdiff_succ, Int.cast_sub, ih _ (Nat.succ_pos _), ih _ hn,
        Function.iterate_succ_apply', fwdDiff, Nat.cast_succ]
  have he := hx P.natDegree 1 zero_lt_one
  rw [P.fwdDiff_iter_degree_eq_factorial, Pi.smul_apply, Pi.natCast_apply, smul_eq_mul] at he
  have hm : 0 < fdiff P.natDegree Q 1 := by
    have ht : (0 : ℚ) < fdiff P.natDegree Q 1 := by
      rw [he]
      exact mul_pos hc (Nat.cast_pos.mpr (Nat.factorial_pos _))
    exact_mod_cast ht
  refine ⟨⟨P.natDegree, (fdiff P.natDegree Q 1).toNat, hd, by omega⟩, poly_degree _, ?_⟩
  rw [poly_lc]
  change ((fdiff P.natDegree Q 1).toNat : ℚ) / P.natDegree.factorial = P.leadingCoeff
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hm.le, he, mul_div_cancel_right₀ _ (by positivity)]

end CanonicalIndex

/-- All representatives indexed by positive `(d,m)` simultaneously. This contains
all ordinary powers and all simplex numbers, identifying their common linear term. -/
theorem canonical_independent {b : ℕ} (hb : 1 < b) :
    AlgebraicIndependent ℚ (fun i : CanonicalIndex => concat i.values b) :=
  polynomial_concatenations_independent hb CanonicalIndex.poly CanonicalIndex.values
    (fun i => by rw [i.poly_degree]; exact i.hd)
    (fun i n _ => i.poly_eval n) CanonicalIndex.pos CanonicalIndex.signature_injective

theorem canonical_algebraic {b : ℕ} (hb : 1 < b) :
    AlgebraicIndependent (Subalgebra.algebraicClosure ℚ ℂ)
      (fun i : CanonicalIndex => (concat i.values b : ℂ)) :=
  independent_complex_algebraic (canonical_independent hb)

/-- All positive powers in one fixed base, indexed by `k` with degree `k + 1`. -/
theorem integer_powers_independent {b : ℕ} (hb : 1 < b) :
    AlgebraicIndependent ℚ (fun k : ℕ => concat (fun n => (n : ℤ) ^ (k + 1)) b) := by
  let f : ℕ → CanonicalIndex := fun k =>
    ⟨k + 1, (k + 1).factorial, Nat.succ_pos k, Nat.factorial_pos _⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact Nat.succ.inj (congrArg CanonicalIndex.d hij)
  have he (k : ℕ) : (f k).values = (fun n : ℕ => (n : ℤ) ^ (k + 1)) :=
    funext (CanonicalIndex.values_power _ _)
  have h := (canonical_independent hb).comp f hf
  simpa only [Function.comp_def, he] using h

/-- All simplex numbers, including the triangular and tetrahedral sequences. -/
theorem figurate_independent {b : ℕ} (hb : 1 < b) :
    AlgebraicIndependent ℚ
      (fun k : ℕ => concat (fun n => ((n + k).choose (k + 1) : ℤ)) b) := by
  let f : ℕ → CanonicalIndex := fun k => ⟨k + 1, 1, Nat.succ_pos k, Nat.zero_lt_one⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact Nat.succ.inj (congrArg CanonicalIndex.d hij)
  have he (k : ℕ) : (f k).values = (fun n => ((n + k).choose (k + 1) : ℤ)) := by
    funext n
    unfold f
    rw [CanonicalIndex.values_simplex, show n + (k + 1) - 1 = n + k by omega]
  have h := (canonical_independent hb).comp f hf
  simpa only [Function.comp_def, he] using h

/-- In particular the classical decimal made of the triangular numbers is
transcendental, as a direct member of the independent family. -/
theorem triangular_transcendental :
    Transcendental ℚ (concat (fun n => ((n + 1).choose 2 : ℤ)) 10) :=
  (figurate_independent (b := 10) (by decide)).transcendental 1

/-- With a different section one may concatenate every positive integer multiple
of every power, including the multiples by powers of the radix. -/
theorem scaled_powers_independent {b : ℕ} (hb : 1 < b) :
    AlgebraicIndependent ℚ
      (fun i : CanonicalIndex => concat (fun n => (i.m : ℤ) * (n : ℤ) ^ i.d) b) := by
  let P (i : CanonicalIndex) : Polynomial ℚ :=
    Polynomial.C (i.m : ℚ) * Polynomial.X ^ i.d
  have hd (i : CanonicalIndex) : (P i).natDegree = i.d := by
    have hi := i.hm
    unfold P
    rw [Polynomial.natDegree_C_mul (by positivity), Polynomial.natDegree_X_pow]
  have hc (i : CanonicalIndex) : (P i).leadingCoeff = (i.m : ℚ) := by
    unfold P
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_pow,
      mul_one]
  apply polynomial_concatenations_independent hb P
  · intro i
    rw [hd]
    exact i.hd
  · intro i n _
    simp only [P, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  · intro i n hn
    exact mul_pos (by exact_mod_cast i.hm) (pow_pos (by exact_mod_cast hn) _)
  · rintro ⟨d, m, h₁, h₂⟩ ⟨e, n, h₃, h₄⟩ he
    simp only [hd, hc, Prod.mk.injEq, Nat.cast_inj] at he
    obtain ⟨rfl, rfl⟩ := he
    rfl

end PolySeam
end

#print axioms PolySeam.CanonicalIndex.signature_injective
#print axioms PolySeam.CanonicalIndex.signature_surjective
#print axioms PolySeam.canonical_independent
#print axioms PolySeam.canonical_algebraic
#print axioms PolySeam.integer_powers_independent
#print axioms PolySeam.figurate_independent
#print axioms PolySeam.triangular_transcendental
#print axioms PolySeam.scaled_powers_independent
