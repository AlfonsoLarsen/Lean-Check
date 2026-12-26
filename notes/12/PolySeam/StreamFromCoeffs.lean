module
public import PolySeam.EffectiveStream

@[expose] public section
/-! # Evaluation from a rational coefficient array

A coefficient function and a degree suffice for computing the stream
constants without implementing arithmetic in the abstract polynomial ring.
The comparison theorems identify each result with its polynomial version.
-/
namespace PolySeam
open Finset

/-- Evaluate the input sequence from its rational coefficients. -/
def digitFromCoeffs (d : ℕ) (a : ℕ → ℚ) (n : ℕ) : ℤ :=
  ⌊∑ j ∈ range (d+1), a j * (n:ℚ)^j⌋

/-- Number of initial values to remove. -/
def shiftFromCoeffs (d : ℕ) (a : ℕ → ℚ) : ℕ :=
  differenceStart (fun n => digitFromCoeffs d a (n+1)) d (d-1) + 1

/-- Binomial translation, truncated at the declared degree. -/
def translatedFromCoeffs (d : ℕ) (a : ℕ → ℚ) (i : ℕ) : ℚ :=
  let L := shiftFromCoeffs d a
  ∑ j ∈ range (d+1), a j * ((L:ℚ)^(j-i) * j.choose i)

/-- Constant part of the affine transformation. -/
def affineAFromCoeffs (b d : ℕ) (a : ℕ → ℚ) : ℚ :=
  let Q := digitFromCoeffs d a
  ∑ i ∈ range (shiftFromCoeffs d a),
    ((Q (i+1)).toNat : ℚ) / (b:ℚ)^concatLength Q b (i+1)

/-- Multiplicative part of the affine transformation. -/
def affineCFromCoeffs (b d : ℕ) (a : ℕ → ℚ) : ℚ :=
  ((b:ℚ)^concatLength (digitFromCoeffs d a) b (shiftFromCoeffs d a))⁻¹

/-- Stream bound from the base, degree and coefficient array alone. -/
def streamFromCoeffs (b d : ℕ) (a : ℕ → ℚ) : ℕ :=
  let k := translatedFromCoeffs d a
  let α := affineAFromCoeffs b d a
  let β := affineCFromCoeffs b d a
  let p := max (max α.num.natAbs α.den) (max β.num.natAbs β.den)
  max (max (d+1) p) (max (calendarEstimate d b (a d) k) (2 * potentialEstimate d (a d) k))

theorem digitFromCoeffs_eq (P : Polynomial ℚ) :
    digitFromCoeffs P.natDegree P.coeff = digitInput P := by
  funext n
  rw [digitFromCoeffs, digitInput, Polynomial.eval_eq_sum_range]

theorem shiftFromCoeffs_eq (P : Polynomial ℚ) :
    shiftFromCoeffs P.natDegree P.coeff = streamShift P := by
  rw [shiftFromCoeffs, digitFromCoeffs_eq, streamShift]

theorem translatedFromCoeffs_eq (P : Polynomial ℚ) :
    translatedFromCoeffs P.natDegree P.coeff = shiftCoeff P (streamShift P) := by
  funext i
  rw [translatedFromCoeffs, shiftFromCoeffs_eq, shiftCoeff]

theorem affineAFromCoeffs_eq (P : Polynomial ℚ) (b : ℕ) :
    affineAFromCoeffs b P.natDegree P.coeff = affineA P b := by
  rw [affineAFromCoeffs, digitFromCoeffs_eq, shiftFromCoeffs_eq, affineA]

theorem affineCFromCoeffs_eq (P : Polynomial ℚ) (b : ℕ) :
    affineCFromCoeffs b P.natDegree P.coeff = affineC P b := by
  rw [affineCFromCoeffs, digitFromCoeffs_eq, shiftFromCoeffs_eq, affineC]

theorem streamFromCoeffs_eq (P : Polynomial ℚ) (b : ℕ) :
    streamFromCoeffs b P.natDegree P.coeff = streamEstimate P b := by
  rw [streamFromCoeffs, translatedFromCoeffs_eq, affineAFromCoeffs_eq, affineCFromCoeffs_eq]
  rfl

end PolySeam

#print axioms PolySeam.streamFromCoeffs_eq
