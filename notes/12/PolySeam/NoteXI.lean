module
public import PolySeam.Examples
public import PolySeam.Measure

@[expose] public section
/-! # Recovery of the two conclusions of Note XI

The two definitions below reproduce the expressions in Digits.lean and
Setup.lean of Note XI in a fresh namespace. No result of Note XI is imported.
-/
noncomputable section
namespace PolySeam.NoteXI
open Finset

def concat (m : ℕ) : ℝ :=
  ∑' i : ℕ, (((i+1:ℕ)^(m+1) : ℕ) : ℝ) /
    (10 : ℝ)^(∑ j ∈ Finset.range (i+1), (Nat.log 10 ((j+1)^(m+1)) + 1))

def digits (n : ℕ) := concat (n-1)

theorem concat_eq (m : ℕ) :
    concat m = PolySeam.concat (fun n => (n : ℤ)^(m+1)) 10 := by
  simp only [concat, PolySeam.concat, concatTerm, concatLength, ← Int.natCast_pow, Int.toNat_natCast, Nat.cast_ofNat]

theorem integer_powers_independent : AlgebraicIndependent ℚ concat := by
  rw [show concat = _ from funext concat_eq]
  exact PolySeam.integer_powers_independent (by decide)

/-- Real logarithmic height and the same positive exponent indexing as in XI. -/
theorem integer_powers_measure (S : Finset ℕ) (hs : ∀ n ∈ S, 0 < n) (d : ℕ) :
    ∃ K : ℕ, ∀ H : ℝ, 0 ≤ H → ∀ P : MvPolynomial (↥S) ℤ, P ≠ 0 →
      P.totalDegree ≤ d → (∀ v, |(P.coeff v : ℝ)| ≤ (10:ℝ)^H) →
      (10:ℝ)^(-((K:ℝ)*(H+1))) ≤ |MvPolynomial.aeval (fun i : ↥S => digits i.val) P| := by
  let A (i : ↥S) : Polynomial ℚ := Polynomial.X^i.val
  let Q (i : ↥S) (n : ℕ) : ℤ := (n:ℤ)^i.val
  have hd (i : ↥S) : 0 < (A i).natDegree := by
    rw [show (A i).natDegree = i.val from Polynomial.natDegree_X_pow _]
    exact hs i.val i.property
  have he (i : ↥S) (n : ℕ) (_hn : 0 < n) : (Q i n : ℚ) = (A i).eval (n:ℚ) := by
    simp [Q,A]
  have hp (i : ↥S) (n : ℕ) (hn : 0 < n) : 0 < Q i n := pow_pos (by exact_mod_cast hn) _
  have hi : Function.Injective (fun i => ((A i).natDegree,(A i).leadingCoeff)) := by
    intro i j h
    exact Subtype.ext (by simpa only [A,Polynomial.natDegree_X_pow] using (Prod.mk.inj h).1)
  obtain ⟨K,hK⟩ := polynomial_concatenations_measure (b := 10) (by decide) A Q hd he hp hi d
  refine ⟨K,?_⟩
  intro H hH P hP hD hcoeff
  have h10 : (1:ℝ) ≤ 10 := by norm_num
  have h2 : (2:ℝ) ≤ (10:ℝ)^(H+1) := by
    have h := Real.rpow_le_rpow_of_exponent_le h10 (show (1:ℝ) ≤ H+1 by linarith)
    rw [Real.rpow_one] at h
    exact le_trans (by norm_num) h
  have h := hK P _ hP hD h2 (fun v => (hcoeff v).trans
    (Real.rpow_le_rpow_of_exponent_le h10 (le_add_of_nonneg_right zero_le_one)))
  have hfun (i : ↥S) : digits i.val = PolySeam.concat (Q i) 10 := by
    rw [digits,concat_eq,Nat.sub_add_cancel (hs _ i.property)]
  rw [funext hfun, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 10), mul_comm (K:ℝ),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 10), ← one_div]
  exact ((div_lt_iff₀ (by positivity)).mpr h).le

end PolySeam.NoteXI
end
