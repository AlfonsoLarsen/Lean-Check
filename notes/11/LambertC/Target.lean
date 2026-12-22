import LambertC.Necessity

/-!
# Lambert in the complex plane: the two conjugate families, and the target

* `indep_iff_of_mix`: replacing each pair `(x, y)` by `(x + i y, x - i y)` does not change
  algebraic independence, because `i` and `1/2` are scalars.
* `coord_indep_iff_conjPair`: the real and imaginary parts of the moments are independent iff
  the moments at `α` and at `conj α`, together, are independent.
* `Sufficiency`: the sufficiency half of the paper (sections 3–11), recorded as a statement.
  It is **not** proved in this file.
* `criterion_of_sufficiency`: the full criterion, conditional on `Sufficiency`.
-/

open MvPolynomial Filter Topology ComplexConjugate

namespace LambertC

/-- The moments at `α` (flag `false`) and at `conj α` (flag `true`). -/
noncomputable def conjPair (α : ℂ) (u : ℕ → ℕ) (i : ℕ × Bool) : ℂ :=
  if i.2 then moment (conj α) u i.1 else moment α u i.1

theorem moment_conj (α : ℂ) (u : ℕ → ℕ) (s : ℕ) :
    moment (conj α) u s = conj (moment α u s) := by
  unfold moment term
  rw [Complex.conj_tsum]
  congr 1
  funext k
  simp [map_div₀]

/-- Linear change of coordinates `(x, y) ↦ (x + i y, x - i y)` with `i² = -1`, `2h = 1`. -/
theorem indep_iff_of_mix {ι K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (x y : ι × Bool → A) (i h : K) (hi : i * i = -1) (hh : 2 * h = 1)
    (hf : ∀ s, y (s, false) = x (s, false) + algebraMap K A i * x (s, true))
    (ht : ∀ s, y (s, true) = x (s, false) - algebraMap K A i * x (s, true)) :
    AlgebraicIndependent K x ↔ AlgebraicIndependent K y := by
  let φ : MvPolynomial (ι × Bool) K →ₐ[K] MvPolynomial (ι × Bool) K :=
    aeval fun j => if j.2 then X (j.1, false) - C i * X (j.1, true)
      else X (j.1, false) + C i * X (j.1, true)
  let ψ : MvPolynomial (ι × Bool) K →ₐ[K] MvPolynomial (ι × Bool) K :=
    aeval fun j => if j.2 then C (i * h) * (X (j.1, true) - X (j.1, false))
      else C h * (X (j.1, false) + X (j.1, true))
  have hφf : ∀ s, φ (X (s, false)) = X (s, false) + C i * X (s, true) := fun s => by simp [φ]
  have hφt : ∀ s, φ (X (s, true)) = X (s, false) - C i * X (s, true) := fun s => by simp [φ]
  have hψf : ∀ s, ψ (X (s, false)) = C h * (X (s, false) + X (s, true)) :=
    fun s => by simp [ψ]
  have hψt : ∀ s, ψ (X (s, true)) = C (i * h) * (X (s, true) - X (s, false)) :=
    fun s => by simp [ψ]
  have eI : (C i : MvPolynomial (ι × Bool) K) * C i = -1 := by
    rw [← C_mul, hi, map_neg, map_one]
  have eH : 2 * (C h : MvPolynomial (ι × Bool) K) = 1 := by
    have := congrArg (C : K → MvPolynomial (ι × Bool) K) hh
    rwa [C_mul, map_one, map_ofNat] at this
  have ei : algebraMap K A i * algebraMap K A i = -1 := by
    rw [← map_mul, hi, map_neg, map_one]
  have eh : 2 * algebraMap K A h = 1 := by
    have := congrArg (algebraMap K A) hh
    rwa [map_mul, map_one, map_ofNat] at this
  have hψφ : ∀ p, ψ (φ p) = p := by
    intro p
    have : ψ.comp φ = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext
      rintro ⟨s, _ | _⟩
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, hφf, map_add, map_mul, hψf, hψt,
          algHom_C, algebraMap_eq, C_mul]
        linear_combination (C h * (X (s, true) - X (s, false))) * eI + X (s, false) * eH
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, hφt, map_sub, map_mul, hψf, hψt,
          algHom_C, algebraMap_eq, C_mul]
        linear_combination (-(C h * (X (s, true) - X (s, false)))) * eI + X (s, true) * eH
    exact DFunLike.congr_fun this p
  have hφψ : ∀ p, φ (ψ p) = p := by
    intro p
    have : φ.comp ψ = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext
      rintro ⟨s, _ | _⟩
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, hψf, map_add, map_mul, hφf, hφt,
          algHom_C, algebraMap_eq]
        linear_combination X (s, false) * eH
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, hψt, map_sub, map_mul, hφf, hφt,
          algHom_C, algebraMap_eq, C_mul]
        linear_combination (-2 * C h * X (s, true)) * eI + X (s, true) * eH
    exact DFunLike.congr_fun this p
  have hy : aeval y = (aeval x).comp φ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨s, _ | _⟩
    · simp only [AlgHom.comp_apply, aeval_X, hφf, map_add, map_mul, aeval_C]
      exact hf s
    · simp only [AlgHom.comp_apply, aeval_X, hφt, map_sub, map_mul, aeval_C]
      exact ht s
  have hx : aeval x = (aeval y).comp ψ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨s, _ | _⟩
    · simp only [AlgHom.comp_apply, aeval_X, hψf, map_add, map_mul, aeval_C, hf, ht]
      linear_combination (-x (s, false)) * eh
    · simp only [AlgHom.comp_apply, aeval_X, hψt, map_sub, map_mul, aeval_C, hf, ht]
      linear_combination (2 * algebraMap K A h * x (s, true)) * ei + (-x (s, true)) * eh
  simp only [algebraicIndependent_iff_injective_aeval]
  constructor
  · intro hinj
    rw [hy, AlgHom.coe_comp]
    exact hinj.comp (Function.LeftInverse.injective hψφ)
  · intro hinj
    rw [hx, AlgHom.coe_comp]
    exact hinj.comp (Function.LeftInverse.injective hφψ)

/-- Real and imaginary parts are independent iff the two conjugate families are, jointly. -/
theorem coord_indep_iff_conjPair (α : ℂ) (u : ℕ → ℕ) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (coord α u) ↔
      AlgebraicIndependent (algebraicClosure ℚ ℂ) (conjPair α u) := by
  have hI : Complex.I ∈ algebraicClosure ℚ ℂ := mem_algebraicClosure_iff.mpr isAlgebraic_I
  refine indep_iff_of_mix _ _ (⟨Complex.I, hI⟩ : algebraicClosure ℚ ℂ)
    (algebraMap ℚ (algebraicClosure ℚ ℂ) (1 / 2)) ?_ ?_ ?_ ?_
  · exact Subtype.ext (by simp)
  · rw [← map_ofNat (algebraMap ℚ (algebraicClosure ℚ ℂ)) 2, ← map_mul]
    norm_num
  · intro s
    simp [conjPair, coord, Complex.ext_iff]
  · intro s
    simp [conjPair, coord, moment_conj, Complex.ext_iff]

/-- **Target (not proved here).** The sufficiency half of the paper, for a base `α = ρζ` with
`0 < ρ < 1` and `ζ` a root of unity, and exponents whose ratios tend to `a/b`. -/
def Sufficiency : Prop :=
  ∀ (α : ℂ) (u : ℕ → ℕ) (a b : ℕ), IsAlgebraic ℚ α → α ≠ 0 → ‖α‖ < 1 →
    (∃ n : ℕ, 0 < n ∧ (α / (‖α‖ : ℂ)) ^ n = 1) →
    StrictMono u → (∀ k, 0 < u k) → 2 ≤ b → b < a → Nat.Coprime a b →
    Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)) →
    (∃ᶠ k in atTop, (α ^ u k).im ≠ 0) →
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (coord α u)

/-- **The criterion of the paper, conditional on `Sufficiency`.** Under the paper's hypotheses,
the real and imaginary parts of all the moments are algebraically independent iff `α ^ u k`
is non-real for infinitely many `k`. The direction "independent ⇒ infinitely many non-real"
is proved unconditionally in `LambertC.Necessity`. -/
theorem criterion_of_sufficiency (H : Sufficiency) {α : ℂ} {u : ℕ → ℕ} {a b : ℕ}
    (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (hζ : ∃ n : ℕ, 0 < n ∧ (α / (‖α‖ : ℂ)) ^ n = 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k) (hb : 2 ≤ b) (hab : b < a) (hco : Nat.Coprime a b)
    (hl : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b))) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (coord α u) ↔
      ∃ᶠ k in atTop, (α ^ u k).im ≠ 0 := by
  constructor
  · intro h
    by_contra hc
    rw [not_frequently] at hc
    exact not_independent_of_eventually_real ha u (hc.mono fun k hk => not_not.mp hk) h
  · exact H α u a b ha ha0 ha1 hζ hu hp hb hab hco hl

end LambertC
