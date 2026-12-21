module
public import Leading
public import Normal
public import Algebra
public import Triple
public import Liouville
public import Digits

@[expose] public section


/-!
# Champernowne, Besicovitch and Liouville

The pair consists of the concatenations of positive integers and
positive squares, in base ten. The third coordinate can be ANY one
Liouville number. The final specialization starts at 1!, not at 0!.
-/

noncomputable section
open Finset
namespace Seam

/-- 0.123456789101112... -/
def champernowne : ℝ := concat 0
/-- 0.149162536496481100... -/
def besicovitch : ℝ := concat 1
/-- 0.110001000000... -/
def liouvilleConstant : ℝ := ∑' n : ℕ, 1 / (10:ℝ)^(n+1).factorial

theorem polynomial_measure :
    PolyBound champernowne besicovitch := by
  unfold champernowne besicovitch
  rw [concat_eq 0 (by decide) (conv 0 (by decide)), concat_eq 1 (by decide) (conv 1 (by decide))]
  exact to_bound _ _ leading_estimate

private theorem nonvanishing (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℤ) (t : ℕ × ℕ)
    (ht : t ∈ s) (_ : ∀ r ∈ s, Before r t) (hp : 0 < p t * (-1 : ℤ)^(degree t)) :
    (∑ r ∈ s, (p r:ℝ) * (champernowne^r.1 * besicovitch^r.2)) ≠ 0 := by
  obtain ⟨K, hK⟩ := polynomial_measure s
  let H := s.sup (fun r => (p r).natAbs)
  have hb : ∀ r ∈ s, (p r).natAbs ≤ 10^H :=
    fun _ hr => (show _ ≤ H from Finset.le_sup hr).trans (Nat.lt_pow_self (by decide)).le
  have hne : p t ≠ 0 := fun h => by simp [h] at hp
  exact abs_pos.mp (lt_of_lt_of_le (by positivity) (hK H p hb ⟨t,ht,hne⟩))

theorem champernowne_besicovitch :
    AlgebraicIndependent ℚ ![champernowne, besicovitch] :=
  to_indep _ _ nonvanishing

theorem pair_over_algebraic :
    AlgebraicIndependent (algebraicClosure ℚ ℝ) ![champernowne, besicovitch] :=
  to_indep_algebraic _ _ nonvanishing

theorem with_liouville (z : ℝ) (hz : Liouville z) :
    AlgebraicIndependent ℚ ![champernowne, besicovitch, z] :=
  to_triple _ _ _ (liouville_poly _ _ _ polynomial_measure hz)

theorem with_liouville_over_algebraic (z : ℝ) (hz : Liouville z) :
    AlgebraicIndependent (algebraicClosure ℚ ℝ) ![champernowne, besicovitch, z] :=
  to_triple_algebraic _ _ _ (liouville_poly _ _ _ polynomial_measure hz)

theorem classical_liouville : Liouville liouvilleConstant := by
  have hv : Liouville (liouvilleNumber 10) := by
    simpa using liouville_liouvilleNumber (m := 10) (by decide)
  have ht : liouvilleConstant = liouvilleNumber 10 - ((1/10:ℚ):ℝ) := by
    have he := (LiouvilleNumber.summable (m := 10) (by norm_num)).tsum_eq_zero_add
    unfold liouvilleNumber liouvilleConstant
    rw [he]
    norm_num
  rw [ht, ← forall_liouvilleWith_iff]
  exact fun p => (hv.liouvilleWith p).sub_rat _

theorem champernowne_besicovitch_liouville :
    AlgebraicIndependent ℚ ![champernowne, besicovitch, liouvilleConstant] :=
  with_liouville _ classical_liouville

end Seam
#print axioms Seam.polynomial_measure
#print axioms Seam.champernowne_besicovitch
#print axioms Seam.pair_over_algebraic
#print axioms Seam.with_liouville
#print axioms Seam.with_liouville_over_algebraic
#print axioms Seam.classical_liouville
#print axioms Seam.champernowne_besicovitch_liouville
