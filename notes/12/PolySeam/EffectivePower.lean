module
public import PolySeam.EffectiveExample

@[expose] public section

/-! # A printable exponent

If the full integer is too large to write, one may use the valid exponent
b^E, where E is obtained without computing the enormous powers in scaleK.
-/

namespace PolySeam
namespace Effective

def powerIndex (B D p n : ℕ) := n + ((transferK B D p).log2 + 1)

private theorem powerIndex_bound {b : ℕ} (hb : 1 < b) (B D p n : ℕ) :
    transferK B D (p * b^n) ≤ b ^ powerIndex B D p n := by
  have h₁ : transferK B D (p * b^n) ≤ b^n * transferK B D p := by
    unfold transferK
    rw [Nat.mul_add (b^n)]
    apply Nat.add_le_add (Nat.le_mul_of_pos_left _ (by positivity))
    exact le_of_eq (by ring)
  refine h₁.trans ?_
  rw [powerIndex,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.lt_log2_self.le.trans
    (Nat.pow_le_pow_left (show 2 ≤ b from hb) _))

def Code.index (c : Code) : ℕ :=
  let q := c.J^2 + 1
  let n := max c.start 1 + q
  max (powerIndex c.B c.D (c.b * c.L * n) n)
    (powerIndex c.B c.D ((c.b+1)*c.L*c.L*(q+1)) q)

theorem Code.value_le (c : Code) (hb : 1 < c.b) :
    c.value ≤ c.b ^ c.index := by
  let q := c.J^2 + 1
  let n := max c.start 1 + q
  let p := c.b * c.L * n
  let p' := (c.b+1)*c.L*c.L*(q+1)
  have he : c.streamK = max (p * c.b^n) (p' * c.b^q) := by
    unfold streamK scaleK p p' n q
    congr 1 <;> ring
  rw [Code.value,he]
  rcases le_total (p * c.b^n) (p' * c.b^q) with h | h
  · rw [max_eq_right h]
    exact (powerIndex_bound hb c.B c.D p' q).trans
      (Nat.pow_le_pow_right (zero_lt_one.trans hb) (le_max_right _ _))
  · rw [max_eq_left h]
    exact (powerIndex_bound hb c.B c.D p n).trans
      (Nat.pow_le_pow_right (zero_lt_one.trans hb) (le_max_left _ _))

theorem Code.power_bound (c : Code) (hb : 1 < c.b) {x H : ℝ} (hH : 2 ≤ H)
    (h : 1 / H ^ c.value < x) : 1 / H ^ (c.b ^ c.index) < x := by
  have h₁ : 1 ≤ H := by linarith
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ h₁ (c.value_le hb))) h

end Effective

/-- An alternative effective representation of the bound, with a power
of the input base as the height exponent. -/
theorem polynomialConcat_measure_power {ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}
    (hb : 1 < b) (P : ι → Polynomial ℚ) (hd : ∀ i, 0 < (P i).natDegree)
    (hint : ∀ i n, 0 < (n : ℕ) → ∃ z : ℤ, 0 < z ∧ (P i).eval (n : ℚ) = (z : ℚ))
    (hinj : Function.Injective (fun i => ((P i).natDegree, (P i).leadingCoeff))) (D : ℕ)
    (R : MvPolynomial ι ℤ) (H : ℝ) (hne : R ≠ 0) (hD : R.totalDegree ≤ D)
    (hH : 2 ≤ H) (hc : ∀ m, |(R.coeff m : ℝ)| ≤ H) :
    1 / H ^ (b ^ (effectiveCode b D (fun i => (P i).natDegree) (fun i => (P i).coeff)).index) <
      |MvPolynomial.aeval (fun i => polynomialConcat b (P i)) R| :=
  (effectiveCode b D (fun i => (P i).natDegree) (fun i => (P i).coeff)).power_bound hb hH
    (polynomialConcat_measure_effective hb P hd hint hinj D R H hne hD hH hc)

namespace SquareTriangle

theorem measure_power {b : ℕ} (hb : 1 < b) (D : ℕ) (R : MvPolynomial Bool ℤ) (H : ℝ) (hne : R ≠ 0) (hD : R.totalDegree ≤ D)
    (hH : 2 ≤ H) (hc : ∀ m, |(R.coeff m : ℝ)| ≤ H) :
    1 / H ^ (b ^ (code b D).index) <
      |MvPolynomial.aeval (fun i => concat (digits i) b) R| :=
  (code b D).power_bound hb hH (measure hb D R H hne hD hH hc)

end SquareTriangle
end PolySeam

#print axioms PolySeam.Effective.Code.value_le
#print axioms PolySeam.polynomialConcat_measure_power
#print axioms PolySeam.SquareTriangle.measure_power

