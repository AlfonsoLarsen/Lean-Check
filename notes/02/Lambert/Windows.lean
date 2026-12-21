module

public import Lambert.Auxiliary
public import Lambert.Specialize
public import V2.Mass

/-! Simultaneous specialization of all the estimates and the unconditional theorem. -/

@[expose] public section

open Filter Topology Kepler.Moving
namespace Kepler.Lambert

def VentanasMoviles (B : ℕ) : Prop :=
  ∀ (u : ℕ → ℕ), StrictMono u → (∀ i, 0 < u i) →
  ∀ a b : ℕ, b < a → 2 ≤ b → a.Coprime b →
  Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)) →
  ∀ (E : Subfield ℝ) [NumberField E],
  ∃ A : ℝ, 2 ≤ A ∧ ∀ D : ℕ, 0 < D →
  ∃ (k : ℕ) (P : Fin (D + 1) → E),
    (∀ j, IsIntegral ℤ (((B ^ (4 * (D * u k)) : ℕ) : E) * P j)) ∧
    (∀ σ : E →ₐ[ℚ] ℂ, ∑ j, ‖σ (P j)‖ ≤ A ^ (D * u k)) ∧
    let y := tail B u k
    let z := ∑ j, (P j : ℝ) * y ^ j.val
    0 < |z| ∧ |z| ≤ t B ^ (D ^ 2 * u k)

/-- All moving polynomials are specialized at a single genuine natural index
for each degree. The exponential base is chosen before that degree. -/
theorem ventanas_moviles {B : ℕ} (hB : 2 ≤ B) : VentanasMoviles B := by
  intro u hu hp a b hab hb hcop hlim E hE
  let α : E := (B : E)⁻¹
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
  obtain ⟨P,hP,hne,z,hz,he⟩ := auxiliary hB hu hp hab hb hcop hlim E hD hgap
  have reps := fun i j => mem_R_iff.mp (hP i j)
  choose v hv hi hslow using reps
  have hmass := mass_eval (b := b) (L := L) hu hD α hC hα v hslow
  let Z (k : ℕ) := ∑ j, (spec v α u b L k j : ℝ) * tail B u k ^ j.val
  have hZ : mk Z = Kepler.Fib.evalAux P
      ((mk fun k => t B ^ (u k / b ^ (L + 1))) ^ b) (mk (tail B u)) :=
    spec_eval (B := B) v α u b L (by simp [α,t]) P hv
  have hb' : 0 < b := by omega
  have hs := small_real hB (z := Z) (L := L) hb' hD
    (tiny hB u hu _ (pow_pos hb' _) z hz) (hZ ▸ hne) (hZ.trans he) (hu := hu)
  obtain ⟨k,h1,h2⟩ := (hmass.and hs).exists
  exact ⟨k,spec v α u b L k,spec_clear hB (u := u) (b := b) (L := L) v hi k,h1,h2⟩

end Kepler.Lambert
