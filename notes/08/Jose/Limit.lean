module
public import Jose.EvalDefs

@[expose] public section

/-! Evaluation of finite substitutions, followed by the limit over all finite
sets of labels. Nothing is assumed about how a truncation orders the labels. -/
noncomputable section
open Filter Topology MvPolynomial
namespace Jose
variable {ι σ : Type}

def values (a : ι → ℕ → ℕ) (A : ι × ℕ → σ → ℤ) (b : σ → ℤ) (x : ℝ) : σ → ℝ :=
  fun j => (b j : ℝ) + ∑' v : ι × ℕ, (A v j : ℝ) * x ^ (a v.1 v.2)

theorem finite_limit (a : ι → ℕ → ℕ) (A : ι × ℕ → σ → ℤ) (b : σ → ℤ)
    (x : ℝ) (hx : 0 < x)
    (hs : ∀ j, Summable (fun v : ι × ℕ => |(A v j : ℝ)| * x ^ (a v.1 v.2)))
    (P : MvPolynomial σ ℤ) :
    Tendsto (fun S : Finset (ι × ℕ) =>
      aeval (fun v : ι × ℕ => x ^ (a v.1 v.2)) (subPoly A b S P))
      atTop (𝓝 (aeval (values a A b x) P)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa only [subPoly, aeval_C, MvPolynomial.algebraMap_eq] using
      (tendsto_const_nhds (x := (algebraMap ℤ ℝ c)) (f := atTop (α := Finset (ι × ℕ))))
  | add p q hp hq =>
    simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hs' : Summable (fun v : ι × ℕ => (A v i : ℝ) * x ^ (a v.1 v.2)) := by
      rw [← summable_abs_iff]
      simpa only [abs_mul, abs_of_pos (pow_pos hx _)] using hs i
    have ht : Tendsto (fun S : Finset (ι × ℕ) =>
        (b i : ℝ) + ∑ v ∈ S, (A v i : ℝ) * x ^ (a v.1 v.2))
        atTop (𝓝 (values a A b x i)) :=
      tendsto_const_nhds.add hs'.hasSum
    simpa only [map_mul, subPoly, aeval_X, map_add, map_sum, aeval_C,
      algebraMap_int_eq, Int.coe_castRingHom] using hp.mul ht

end Jose
