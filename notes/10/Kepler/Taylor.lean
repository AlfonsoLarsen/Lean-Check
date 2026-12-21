module

public import Kepler.Jet
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Tactic.Ring

/-! # Resto polinómico continuo para la expansión en la segunda variable -/

@[expose] public section

namespace Kepler.Fib

noncomputable section

def powRest : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | j + 1, y, z => y * powRest j y z + (j : ℝ) * z ^ (j - 1)

lemma powRest_continuous (j : ℕ) :
    Continuous (fun p : ℝ × ℝ × ℝ => powRest j p.2.1 p.2.2) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    exact (continuous_snd.fst.mul ih).add
      (continuous_const.mul (continuous_snd.snd.pow _))

lemma taylor_pow (j : ℕ) (y z : ℝ) :
    y ^ j = z ^ j + (y - z) * ((j : ℝ) * z ^ (j - 1)) +
      (y - z) ^ 2 * powRest j y z := by
  induction j with
  | zero => simp [powRest]
  | succ j ih =>
    rw [pow_succ y, ih, powRest, Nat.cast_succ, Nat.add_sub_cancel]
    cases j with
    | zero => simp; ring
    | succ j =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring

lemma eval_dy_eq {K : Type} [Field K] {D B : ℕ}
    (P : Fin (D * B) → Fin (D + 1) → K) (x z : K) :
    evalAux (dy (D := D) (B := B) P) x z =
      ∑ i, ∑ j, P i j * x ^ i.val * ((j.val : K) * z ^ (j.val - 1)) := by
  unfold evalAux
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlast : dy (D := D) (B := B) P i (Fin.last D) = 0 := by simp [dy]
  rw [Fin.sum_univ_castSucc, hlast, zero_mul, zero_mul, add_zero]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.castSucc.val + 1 < D + 1 := j.succ.isLt
  rw [dy, dite_eq_left hj]
  change ((j.val + 1 : ℕ) : K) * P i j.succ * x ^ i.val * z ^ j.val =
    P i j.succ * x ^ i.val * (((j.val + 1 : ℕ) : K) * z ^ j.val)
  ring

/-- Identidad exacta de Taylor, con un resto continuo incluso en la diagonal. -/
theorem taylor_aux {K : Subfield ℝ} {D B : ℕ}
    (P : Fin (D * B) → Fin (D + 1) → K) :
    ∃ R : ℝ → ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ × ℝ => R p.1 p.2.1 p.2.2) ∧
      ∀ x y z : K, (evalAux (K := ↥K) P x y : ℝ) = (evalAux (K := ↥K) P x z : ℝ) +
        ((y : ℝ) - (z : ℝ)) * (evalAux (K := ↥K) (dy (D := D) (B := B) P) x z : ℝ) +
        ((y : ℝ) - (z : ℝ)) ^ 2 * R (x : ℝ) (y : ℝ) (z : ℝ) := by
  let R (x y z : ℝ) := ∑ i, ∑ j, (P i j : ℝ) * x ^ i.val * powRest j.val y z
  refine ⟨R, ?_, ?_⟩
  · refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (continuous_const.mul (continuous_fst.pow _)).mul (powRest_continuous j.val)
  intro x y z
  rw [eval_dy_eq]
  change K.subtype (evalAux P x y) = K.subtype (evalAux P x z) +
    ((y : ℝ) - (z : ℝ)) *
      K.subtype (∑ i, ∑ j, P i j * x ^ i.val * ((j.val : K) * z ^ (j.val - 1))) +
    ((y : ℝ) - (z : ℝ)) ^ 2 * R x y z
  simp only [evalAux, R, map_sum, map_mul, map_pow, map_natCast, Subfield.subtype_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [taylor_pow j.val (y : ℝ) (z : ℝ)]
  ring

end

end Kepler.Fib
