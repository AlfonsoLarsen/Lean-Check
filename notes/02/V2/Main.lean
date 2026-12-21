module

public import V2.Auxiliary
public import V2.Mass

/-! Simultaneous specialization of all the estimates and the unconditional theorem. -/

@[expose] public section

open Filter Topology Kepler.Fib Kepler.Plan
namespace Kepler.Moving

/-- All moving polynomials are specialized at a single genuine natural index
for each degree. The exponential base is chosen before that degree. -/
theorem ventanas_moviles : VentanasMoviles := by
  intro u hu hp a b hab hb hcop hlim E hE htE
  let α : E := ⟨t, htE⟩
  obtain ⟨c,hc⟩ := Finite.bddAbove_range (fun σ : E →ₐ[ℚ] ℂ => ‖σ α‖)
  let C := max (Real.exp 1) c
  have hC : Real.exp 1 ≤ C := le_max_left _ _
  have hC2 : 2 ≤ C := by
    have h := Real.add_one_le_exp 1
    exact (show (2:ℝ) ≤ Real.exp 1 by linarith).trans hC
  have hα (σ : E →ₐ[ℚ] ℂ) : ‖σ α‖ ≤ C :=
    (hc (Set.mem_range_self σ)).trans (le_max_right _ _)
  refine ⟨C ^ 6,hC2.trans (le_self_pow₀ (one_le_two.trans hC2) (by decide)),?_⟩
  intro D hD
  obtain ⟨L,hgap⟩ := choose_length hab hb D
  obtain ⟨P,hP,hne,z,hz,he⟩ := auxiliary hu hp hab hb hcop hlim htE hD hgap
  have reps := fun i j => mem_R_iff.mp (hP i j)
  choose v hv hi hslow using reps
  have hmass := mass_eval (b := b) (L := L) hu hD α hC hα v hslow
  let Z (k : ℕ) := ∑ j, (spec v α u b L k j : ℝ) * tail u k ^ j.val
  have hZ : mk Z = evalAux P ((mk fun k => t ^ (u k / b ^ (L + 1))) ^ b) (mk (tail u)) :=
    spec_eval v α u b L rfl P hv
  have hb' : 0 < b := by omega
  have hs := small_real (z := Z) (L := L) hb' hD
    (tiny u hu _ (pow_pos hb' _) z hz) (hZ ▸ hne) (hZ.trans he) (hu := hu)
  obtain ⟨k,h1,h2⟩ := (hmass.and hs).exists
  exact ⟨k,spec v α u b L k,spec_integral v α u b L rfl hi k,h1,h2⟩

/-- The real series is convergent on every strictly increasing sequence. -/
theorem summable_reciprocal_fibonacci (u : ℕ → ℕ) (hmono : StrictMono u) :
    Summable (fun k => 1 / (Nat.fib (u k) : ℝ)) :=
  series_summable hmono

/-- A nonintegral rational limiting ratio above one forces transcendence. -/
theorem fibonacci_rational_limit (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (a b : ℕ) (hab : b < a) (hb : 2 ≤ b) (hcop : a.Coprime b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b))) :
    Transcendental ℚ (∑' k, 1 / (Nat.fib (u k) : ℝ)) :=
  trascendencia_condicional ventanas_moviles u hmono hu a b hab hb hcop hlim

end Kepler.Moving
