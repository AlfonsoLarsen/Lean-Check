module
public import Jose.Basic

@[expose] public section

noncomputable section
open MvPolynomial
namespace Jose
variable {ι σ : Type}

def toWord (t : (ι × ℕ) →₀ ℕ) : Multiset (ι × ℕ) := t.toMultiset

def subPoly (A : ι × ℕ → σ → ℤ) (b : σ → ℤ) (S : Finset (ι × ℕ)) :
    MvPolynomial σ ℤ →ₐ[ℤ] MvPolynomial (ι × ℕ) ℤ :=
  aeval (fun j => C (b j) + ∑ v ∈ S, C (A v j) * X v)

def mass (a : ι → ℕ → ℕ) (q : ℝ) (R : MvPolynomial (ι × ℕ) ℤ) : ℝ :=
  ∑ t ∈ R.support, |(R.coeff t : ℝ)| * q ^ (wt a (toWord t))

end Jose
