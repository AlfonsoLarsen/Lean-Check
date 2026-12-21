module
public import Mathlib

/-!
The series that represents a synchronized tail is determined by its
coefficients at pure powers. Every coefficient of a polynomial in several
of these series is already present in all sufficiently long truncations.
-/

@[expose] public section

open Filter
namespace Fred

theorem construct {K : Type} [Field K] (d : ℕ) (hd : 2 ≤ d) (a : ℕ → K) :
    ∃ f : PowerSeries K,
      (∀ n, PowerSeries.coeff n f ≠ 0 ↔ ∃ j : ℕ, n = d ^ j ∧ a j ≠ 0) ∧
      ∀ n : ℕ, ∀ᶠ j : ℕ in atTop,
        (∑ t ∈ Finset.range j, (Polynomial.X : Polynomial K)^(d^t) *
          Polynomial.C (a t)).coeff n = PowerSeries.coeff n f := by
  classical
  let b (n : ℕ) := if h : ∃ j : ℕ, n = d ^ j then a (Classical.choose h) else 0
  have hinj : Function.Injective fun j : ℕ => d ^ j :=
    (pow_right_strictMono₀ (show 1 < d from hd)).injective
  have he (j : ℕ) : b (d ^ j) = a j := by
    have h : ∃ i : ℕ, d ^ j = d ^ i := ⟨j, rfl⟩
    rw [show b (d^j) = _ from dite_eq_left h, hinj (Classical.choose_spec h).symm]
  refine ⟨PowerSeries.mk b, ?_, ?_⟩
  · intro n
    rw [PowerSeries.coeff_mk]
    constructor
    · intro hb
      obtain ⟨j,rfl⟩ : ∃ j : ℕ, n = d ^ j := by
        by_contra h
        exact hb (dite_eq_right h)
      exact ⟨j, rfl, by rwa [he] at hb⟩
    · rintro ⟨j,rfl,h⟩
      rwa [he]
  · intro n
    simp only [← Polynomial.lcoeff_apply, map_sum, PowerSeries.coeff_mk]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    by_cases hn : ∃ t : ℕ, n = d ^ t
    · obtain ⟨t,rfl⟩ := hn
      filter_upwards [eventually_gt_atTop t] with j hj
      rw [Finset.sum_eq_single_of_mem t (Finset.mem_range.mpr hj), he, ite_eq_left rfl, one_mul]
      intro i _ hi
      rw [ite_eq_right (fun hh => hi (hinj hh.symm)), zero_mul]
    · refine Eventually.of_forall fun j => ?_
      rw [show b n = 0 from dite_eq_right hn]
      exact Finset.sum_eq_zero fun i _ => by
        rw [ite_eq_right (fun h => hn ⟨i,h⟩), zero_mul]

/-- The argument needs only coefficientwise stabilization. It does not
evaluate an infinite formal series at an element of the moving field. -/
theorem coeff_stable {ι K : Type} [Field K] (f : ι → PowerSeries K)
    (p : ℕ → ι → Polynomial K)
    (hp : ∀ i n, ∀ᶠ j in atTop, (p j i).coeff n = PowerSeries.coeff n (f i))
    (G : MvPolynomial ι (Polynomial K)) (n : ℕ) :
    ∀ᶠ j in atTop, (MvPolynomial.aeval (p j) G).coeff n =
      PowerSeries.coeff n (MvPolynomial.aeval f G) := by
  induction G using MvPolynomial.induction_on generalizing n with
  | C c =>
    refine Eventually.of_forall fun j => ?_
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
    exact (Polynomial.coeff_coe c n).symm
  | add g h ih ih' =>
    filter_upwards [ih n, ih' n] with j hj hj'
    rw [map_add, map_add, Polynomial.coeff_add, map_add, hj, hj']
  | mul_X g i ih =>
    let A := Finset.HasAntidiagonal.antidiagonal n
    have he : ∀ᶠ j in atTop, ∀ r ∈ A,
        (MvPolynomial.aeval (p j) g).coeff r.1 = PowerSeries.coeff r.1 (MvPolynomial.aeval f g) ∧
        (p j i).coeff r.2 = PowerSeries.coeff r.2 (f i) :=
      A.eventually_all.mpr fun r _ => (ih r.1).and (hp i r.2)
    filter_upwards [he] with j hj
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      Polynomial.coeff_mul, PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun r hr => congrArg₂ (· * ·) (hj r hr).1 (hj r hr).2

end Fred
