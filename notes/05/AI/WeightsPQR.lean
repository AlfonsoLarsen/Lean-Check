module
public import AI.WeightsLinear

/-! Normalizations of the lacunary Eisenstein moments. -/

@[expose] public section
namespace SeamAI
open Filter Topology
noncomputable section

def lacP (q : ℂ) (u : ℕ → ℕ) : ℂ := 1 - 24 * moment q u 1
def lacQ (q : ℂ) (u : ℕ → ℕ) : ℂ := 1 + 240 * moment q u 3
def lacR (q : ℂ) (u : ℕ → ℕ) : ℂ := 1 - 504 * moment q u 5

/-- A linear combination with at least one nonzero algebraic coefficient on
the three series is transcendental, even with an algebraic constant term. -/
theorem lacPQR_transcendental (q : ℂ) (hq : IsAlgebraic ℚ q) (h0 : q ≠ 0) (h1 : ‖q‖ < 1)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 (r:ℝ)))
    {A B C D : ℂ} (hA : IsAlgebraic ℚ A) (hB : IsAlgebraic ℚ B)
    (hC : IsAlgebraic ℚ C) (hD : IsAlgebraic ℚ D) (hne : B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0) :
    Transcendental ℚ (A + B * lacP q u + C * lacQ q u + D * lacR q u) := by
  let c := fun i : ℕ => if i=1 then -(24 * B) else if i=3 then 240*C else -(504*D)
  have hc (i : ℕ) : IsAlgebraic ℚ (c i) := by
    unfold c
    split
    · exact (IsAlgebraic.mul (by exact_mod_cast (isAlgebraic_natCast (R := ℚ) (A := ℂ) 24)) hB).neg
    split
    · exact IsAlgebraic.mul (by exact_mod_cast (isAlgebraic_natCast (R := ℚ) (A := ℂ) 240)) hC
    · exact (IsAlgebraic.mul (by exact_mod_cast (isAlgebraic_natCast (R := ℚ) (A := ℂ) 504)) hD).neg
  have hne' : ∃ i ∈ ({1,3,5} : Finset ℕ), c i ≠ 0 := by
    rcases hne with e|e|e
    · exact ⟨1,by simp,by norm_num [c,e]⟩
    · exact ⟨3,by simp,by norm_num [c,e]⟩
    · exact ⟨5,by simp,by norm_num [c,e]⟩
  intro hh
  apply moment_combination q hq h0 h1 u hu hp r hr hn hl _ c hc hne'
  have he : ∑ i ∈ ({1,3,5} : Finset ℕ), c i * moment q u i =
      (A + B * lacP q u + C * lacQ q u + D * lacR q u) - (A+B+C+D) := by
    norm_num [Finset.sum_insert,c,lacP,lacQ,lacR]
    ring
  rw [he]
  exact hh.sub (((hA.add hB).add hC).add hD)

theorem lacPQR_linear_independent (q : ℂ) (hq : IsAlgebraic ℚ q) (h0 : q ≠ 0) (h1 : ‖q‖ < 1)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 (r:ℝ))) :
    LinearIndependent (algebraicClosure ℚ ℂ) ![1,lacP q u,lacQ q u,lacR q u] := by
  rw [Fintype.linearIndependent_iff]
  intro c h
  have ha (i : Fin 4) : IsAlgebraic ℚ (c i : ℂ) := mem_algebraicClosure_iff.mp (c i).property
  rw [Fin.sum_univ_four] at h
  change (c 0 : ℂ) * 1 + (c 1 : ℂ) * lacP q u + (c 2 : ℂ) * lacQ q u +
    (c 3 : ℂ) * lacR q u = 0 at h
  rw [mul_one] at h
  have hzero : ¬ ((c 1 : ℂ) ≠ 0 ∨ (c 2 : ℂ) ≠ 0 ∨ (c 3 : ℂ) ≠ 0) := fun e =>
    (lacPQR_transcendental q hq h0 h1 u hu hp r hr hn hl (ha 0) (ha 1) (ha 2) (ha 3) e).ne_zero h
  push Not at hzero
  obtain ⟨hB,hC,hD⟩ := hzero
  rw [hB,hC,hD,zero_mul,zero_mul,zero_mul,add_zero,add_zero,add_zero] at h
  intro i
  fin_cases i
  · exact Subtype.ext h
  · exact Subtype.ext hB
  · exact Subtype.ext hC
  · exact Subtype.ext hD

end
end SeamAI
