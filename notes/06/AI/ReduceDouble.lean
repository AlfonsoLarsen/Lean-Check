module

public import AI.Span
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! Two approximate algebraic equations reduce the jet to a bounded rectangle. -/

@[expose] public section
open Kepler.Moving
namespace SeamAI

variable {K : Type} [Field K] {B : Subfield K} {S : Subring K}
  {X x y : K} {N : ℕ}

private lemma reduce_single_pow (hbs : B.toSubring ≤ S) (hx : x ∈ S)
    {p : Polynomial B} (hp : p ≠ 0) (hpx : Scaled S X N (Polynomial.aeval x p))
    (i : ℕ) :
    InSpanMod B S X N (fun k : Fin p.natDegree => x ^ k.val) (x ^ i) := by
  classical
  let Y := (Polynomial.X : Polynomial B) ^ i
  have hmod : InSpanMod B S X N (fun k : Fin p.natDegree => x ^ k.val)
      (Polynomial.aeval x (Y % p)) := by
    by_cases hr : Y % p = 0
    · rw [hr, map_zero]
      exact InSpanMod.zero
    have hd := Polynomial.natDegree_lt_natDegree hr (Polynomial.degree_mod_lt Y hp)
    rw [Polynomial.aeval_eq_sum_range' hd]
    apply Finset.sum_induction _ _ (fun _ _ => InSpanMod.add) InSpanMod.zero
    intro j hj
    exact (InSpanMod.gen (g := fun k : Fin p.natDegree => x ^ k.val)
      ⟨j,Finset.mem_range.mp hj⟩).smul hbs _
  have hdiv : Polynomial.aeval x (Y / p) ∈ S := by
    rw [Polynomial.aeval_eq_sum_range]
    exact S.sum_mem fun j _ => S.mul_mem (hbs ((Y / p).coeff j).property) (S.pow_mem hx _)
  have he := congrArg (Polynomial.aeval x) (EuclideanDomain.div_add_mod Y p)
  rw [map_add, map_mul, show Polynomial.aeval x Y = x ^ i by
    unfold Y; rw [map_pow, Polynomial.aeval_X]] at he
  exact he ▸ (InSpanMod.of_scaled (scMul hpx hdiv)).add hmod

/-- The product of the two degree bounds suffices at every positive precision. -/
theorem reduce_double (hbs : B.toSubring ≤ S) (hX : X ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (hN : 0 < N) {p t : Polynomial B} (hp : p ≠ 0) (ht : t ≠ 0)
    (hpx : Scaled S X N (Polynomial.aeval x p)) (hty : Scaled S X N (Polynomial.aeval y t)) :
    ∃ g : Fin p.natDegree × Fin t.natDegree → K,
      (∀ i, g i ∈ S) ∧ ∀ i j : ℕ, JetSpan B S X N g (x^i*y^j) := by
  let g : Fin p.natDegree × Fin t.natDegree → K := fun u => x^u.1.val * y^u.2.val
  refine ⟨g, fun _ => S.mul_mem (S.pow_mem hx _) (S.pow_mem hy _), ?_⟩
  intro i j
  exact (reduce_single_pow hbs hx hp hpx i).mul (reduce_single_pow hbs hy ht hty j)
    hbs hX (fun _ => S.pow_mem hx _) (fun _ => S.pow_mem hy _)
    (fun a b => JetSpan.gen (g := g) (a,b) hN)

end SeamAI
