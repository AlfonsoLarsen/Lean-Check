module

public import Star.NeighborEstimates

/-! Reduction of adjacent Fibonacci, Pell and Lucas products to the same grid argument. -/

@[expose] public section

open Filter Topology Seam

namespace Star
noncomputable section

/-- The signs in the two denominators can vary from one index to the next. -/
theorem neighbor_signs (core : NeighborGoal)
    (α : ℂ) (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0) (hα1 : ‖α‖ < 1)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ)))
    (σ : ℕ → ℂ) (hσ : ∀ k, σ k = 1 ∨ σ k = -1) :
    Transcendental ℚ (∑' k, (α ^ u k / (1 - σ k * (α ^ u k)^2)) *
      (α ^ u (k+1) / (1 - σ (k+1) * (α ^ u (k+1))^2))) := by
  intro hsum
  let y := ∑' k, (α ^ u k / (1 - σ k * (α ^ u k)^2)) *
    (α ^ u (k+1) / (1 - σ (k+1) * (α ^ u (k+1))^2))
  have hz : ∀ n : ℕ, IsAlgebraic ℚ ((0 : Polynomial ℂ).coeff n) :=
    fun n => by rw [Polynomial.coeff_zero]; exact isAlgebraic_zero
  obtain ⟨E,hE,haE,hyE,_,_⟩ := fixed_data_field 0 0 hz hz α y hα hsum
  let _ : NumberField E := hE
  let α' : E := ⟨α,haE⟩
  let S : E := ⟨y,hyE⟩
  have hmem (k : ℕ) : σ k ∈ E := by
    rcases hσ k with h|h
    · rw [h]
      exact E.one_mem
    · rw [h]
      exact E.neg_mem E.one_mem
  let s (k : ℕ) : E := ⟨σ k,hmem k⟩
  have hs (k : ℕ) : s k = 1 ∨ s k = -1 := by
    rcases hσ k with h|h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have ha0 : α' ≠ 0 := fun h => hα0 (congrArg (fun x : E => (x : ℂ)) h)
  have ha1 : ‖(α' : ℂ)‖ < 1 := hα1
  let z := fun k => nsign α' u s k * nsign α' u s (k+1)
  have hS : (S : ℂ) = ∑' k, (z k : ℂ) := by
    simp only [z, nsign, Subfield.coe_div, SubmonoidClass.coe_pow, Subfield.coe_sub,
      Subfield.coe_one, Subfield.coe_mul]
    rfl
  obtain ⟨a,b,hab,hb,hc,hq⟩ := fixed_ratio_parts r hr hn
  have hr' : (1:ℝ) < r := by exact_mod_cast hr
  have hrec (k : ℕ) : part S z k = z k + part S z (k+1) := by
    simp only [part, Finset.sum_range_succ]
    ring
  exact core hab hb hc hmono hu (by rwa [hq]) ha0 ha1 (part S z) s hs hrec
    (neighbor_height α' S hmono hu hr' hlim s hs)
    (neighbor_tail_limit ha0 ha1 hmono hu hr' hlim s hs S hS)

/-- For a binary Binet law a single algebraic factor c² can be taken outside the sum. -/
theorem neighbor_binary (core : NeighborGoal)
    {A : ℕ → ℕ} {a c e : ℝ} (H : BinaryLaw A a c e)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / ((A (u k) : ℝ) * A (u (k+1)))) := by
  let s (k : ℕ) : ℂ := ↑(e * (-1 : ℝ)^u k)
  have hs (k : ℕ) : s k = 1 ∨ s k = -1 := by
    rcases H.sign_at (u k) with h|h <;> unfold s <;> rw [h] <;> simp
  have hp := inv_pos.mpr (zero_lt_one.trans H.large)
  have ht := neighbor_signs core (↑(a⁻¹) : ℂ) (IsAlgebraic.algebraMap (A := ℂ) H.alg.inv)
    (Complex.ofReal_ne_zero.mpr hp.ne')
    (by rw [Complex.norm_of_nonneg hp.le]; exact inv_lt_one_of_one_lt₀ H.large)
    u hmono hu r hr hn hlim s hs
  let z (k : ℕ) := a⁻¹ ^ u k / (1 - e * (-1 : ℝ)^u k * (a⁻¹ ^ u k)^2)
  have ht' : Transcendental ℚ (∑' k, z k * z (k+1)) := by
    apply controls_real
    rw [Complex.ofReal_tsum]
    simpa [s,z] using ht
  have hterm (k : ℕ) : 1 / ((A (u k) : ℝ) * A (u (k+1))) =
      (c*c) * (z k * z (k+1)) := by
    rw [mul_mul_mul_comm, show c * z k = 1 / (A (u k) : ℝ) from (H.reciprocal _).symm,
      show c * z (k+1) = 1 / (A (u (k+1)) : ℝ) from (H.reciprocal _).symm,
      div_mul_div_comm, one_mul]
  simp_rw [hterm]
  rw [tsum_mul_left]
  intro h
  apply ht'
  simpa only [inv_mul_cancel_left₀ (mul_ne_zero H.ne H.ne)] using
    (H.coeff.mul H.coeff).inv.mul h

theorem neighbor_fibonacci (core : NeighborGoal)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / ((Nat.fib (u k) : ℝ) * Nat.fib (u (k+1)))) :=
  neighbor_binary core fibonacci_law u hmono hu r hr hn hlim

theorem neighbor_pell (core : NeighborGoal)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / ((pell (u k) : ℝ) * pell (u (k+1)))) :=
  neighbor_binary core pell_law u hmono hu r hr hn hlim

theorem neighbor_lucas (core : NeighborGoal)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / ((lucas (u k) : ℝ) * lucas (u (k+1)))) :=
  neighbor_binary core lucas_law u hmono hu r hr hn hlim

end
end Star
