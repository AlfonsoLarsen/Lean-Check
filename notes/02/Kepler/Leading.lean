module

public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Field.Subfield.Basic

/-! The first nonzero term of a polynomial along a positive null sequence. -/

@[expose] public section

namespace Kepler.Fib

open Filter Topology Polynomial

/-- The leading exponent of f in the parameter u is m, with a nonzero limiting coefficient. -/
def Leads (u f : ℕ → ℝ) (m : ℕ) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun n => f n / u n ^ m) atTop (𝓝 c)

/-- A polynomial evaluated at u² tends to its constant coefficient as u tends to 0. -/
theorem poly_limit {K : Subfield ℝ} (f : Polynomial K) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (x : ℕ → K) (hx : ∀ n, (x n : ℝ) = (u n) ^ 2) :
    Tendsto (fun n => ((f.eval (x n) : K) : ℝ)) atTop (𝓝 ((f.coeff 0 : K) : ℝ)) := by
  have ht : Tendsto (fun n => K.subtype (x n)) atTop (𝓝 0) := by
    change Tendsto (fun n => (x n : ℝ)) atTop (𝓝 0)
    simp_rw [hx]
    simpa using hu.pow 2
  change Tendsto (fun n => K.subtype (f.eval (x n))) atTop (𝓝 (K.subtype (f.coeff 0)))
  simpa only [Function.comp_def, eval₂_at_apply, eval₂_at_zero] using
    ((f.continuous_eval₂ K.subtype).tendsto 0).comp ht

/-- Factoring out the smallest power of X leaves a polynomial whose constant
coefficient is nonzero. Evaluating at u² doubles that smallest exponent. -/
theorem poly_leads {K : Subfield ℝ} (f : Polynomial K) (hf : f ≠ 0) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hp : ∀ n, 0 < u n)
    (x : ℕ → K) (hx : ∀ n, (x n : ℝ) = (u n) ^ 2) :
    ∃ m : ℕ, f.coeff m ≠ 0 ∧ (∀ j, f.coeff j ≠ 0 → m ≤ j) ∧
      Leads u (fun n => ((f.eval (x n) : K) : ℝ)) (2*m) := by
  let m := f.natTrailingDegree
  have hm : f.coeff m ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr hf
  have hd : X ^ m ∣ f :=
    X_pow_dvd_iff.mpr fun _ hj => coeff_eq_zero_of_lt_natTrailingDegree hj
  obtain ⟨g, hg⟩ := hd
  have he : f.coeff m = g.coeff 0 := by
    rw [hg]
    simpa using coeff_X_pow_mul g m 0
  refine ⟨m, hm, fun _ hj => natTrailingDegree_le_of_ne_zero hj, (g.coeff 0 : ℝ), ?_, ?_⟩
  · exact fun h => hm (he.trans (Subtype.ext h))
  · refine (poly_limit g hu x hx).congr' (Filter.Eventually.of_forall fun n => ?_)
    change K.subtype (g.eval (x n)) = K.subtype (f.eval (x n)) / u n ^ (2*m)
    rw [hg, eval_mul, eval_pow, eval_X, map_mul, map_pow,
      show K.subtype (x n) = (u n) ^ 2 from hx n, pow_mul,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ (hp n).ne'))]

end Kepler.Fib
