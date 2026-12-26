module
public import PolySeam.EffectiveFamily
public import PolySeam.EffectiveMeasure
public import PolySeam.EffectiveSolver
public import PolySeam.EffectiveRadius

@[expose] public section

/-! # Effective power measure for polynomial concatenations

The executable inputs are a radix, a degree cap, the degrees of the
polynomials and their rational coefficient tables in ascending order.
Only entries up to the indicated degree are read. The proof works with
the original rational polynomials and does not require the user to supply
a search witness or a threshold for any eventual inequality.
-/

namespace PolySeam
open Effective
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : ℕ}

/-- Compact description of an exponent, without expanding the large powers. -/
def effectiveCode (b D : ℕ) (d : ι → ℕ) (a : ι → ℕ → ℚ) : Code :=
  let f := phases b d a
  let L := precision f D (width f D) (width_tendsto f D)
  codeAt ι b (familyB b D d a) D L (width f D L)

/-- Computable exponent. Its validity is conditional on the hypotheses of
`polynomialConcat_measure_effective`, independently of the cost of writing
out the resulting integer. -/
def effectiveK (b D : ℕ) (d : ι → ℕ) (a : ι → ℕ → ℚ) : ℕ :=
  (effectiveCode b D d a).value

/-- Uniform over every nonzero test polynomial and every allowed height.
The code uses the original, unshifted coefficients. -/
theorem polynomialConcat_measure_effective (hb : 1 < b) (P : ι → Polynomial ℚ)
    (hd : ∀ i, 0 < (P i).natDegree)
    (hint : ∀ i n, 0 < (n : ℕ) → ∃ z : ℤ, 0 < z ∧ (P i).eval (n : ℚ) = (z : ℚ))
    (hinj : Function.Injective (fun i => ((P i).natDegree, (P i).leadingCoeff))) (D : ℕ) :
    ∀ (R : MvPolynomial ι ℤ) (H : ℝ), R ≠ 0 → R.totalDegree ≤ D → 2 ≤ H →
      (∀ m, |(R.coeff m : ℝ)| ≤ H) →
      1 / H ^ effectiveK b D (fun i => (P i).natDegree) (fun i => (P i).coeff) <
        |MvPolynomial.aeval (fun i => polynomialConcat b (P i)) R| := by
  let d := fun i => (P i).natDegree
  let a : ι → ℕ → ℚ := fun i => (P i).coeff
  let f := phases b d a
  let B := familyB b D d a
  let L := precision f D (width f D) (width_tendsto f D)
  let W := width f D L
  let c := codeAt ι b B D L W
  obtain ⟨S,hS,hf,hw,hm,_,he,hcard,hcount,hbound⟩ := family_data hb P hd hint hinj D
  have hinj' : Function.Injective (fun i => (f.d i, f.c i)) := hinj
  have hc : check (oracle f) D L W :=
    precision_spec hf hinj' D (width f D) (width_tendsto f D)
  have ha : Correct (weight S) (correction S) (oracle f) := by
    rw [hw,hm]
    exact oracle_correct hf
  have hR : Covers S D L W := by
    have hws : weight S = f.w := hw
    have hr := width_spec hf D L
    constructor
    · intro i k hk
      change weight S (i,k) ≤ _
      rw [hws]
      exact hr.1 i k hk
    · intro i
      change _ < weight S (i,W)
      rw [hws]
      exact hr.2 i
  intro R H hne hD hH hcoeff
  have hp : 0 < H := by linarith
  apply (div_lt_iff₀ (pow_pos hp _)).mpr
  rw [show (fun i => polynomialConcat b (P i)) = _ from funext he]
  apply effective_transfer (fun i => (S i).x) B D c.streamK
    (fun s hs hperm ht hsize => stream_bound hS ha hc hR s hs hperm ht (hsize.trans hcount))
    (fun i => affineA (P i) b) (fun i => affineC (P i) b)
    (fun i => affineC_ne (P i) hb) hcard _ _ R H hne hD hH hcoeff
  · intro i
    obtain ⟨h₁,h₂,_⟩ := affineEstimate (P i) b
    exact ⟨h₁.trans (hbound i),h₂.trans (hbound i)⟩
  · intro i
    obtain ⟨_,_,h₁,h₂⟩ := affineEstimate (P i) b
    exact ⟨h₁.trans (hbound i),h₂.trans (hbound i)⟩

/-- The constant test polynomial forces the returned exponent to be positive. -/
theorem effectiveK_pos
    (hb : 1 < b) (P : ι → Polynomial ℚ) (hd : ∀ i, 0 < (P i).natDegree)
    (hint : ∀ i n, 0 < (n : ℕ) → ∃ z : ℤ, 0 < z ∧ (P i).eval (n : ℚ) = (z : ℚ))
    (hinj : Function.Injective (fun i => ((P i).natDegree, (P i).leadingCoeff))) (D : ℕ) :
    0 < effectiveK b D (fun i => (P i).natDegree) (fun i => (P i).coeff) := by
  have h := polynomialConcat_measure_effective hb P hd hint hinj D 1 2 one_ne_zero
    (by simp) le_rfl (fun m => by rw [MvPolynomial.coeff_one]; split <;> norm_num)
  apply Nat.pos_of_ne_zero
  intro he
  rw [he,pow_zero,map_one] at h
  norm_num at h

end PolySeam

#print axioms PolySeam.effectiveK_pos
#print axioms PolySeam.polynomialConcat_measure_effective

