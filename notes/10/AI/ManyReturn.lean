module

public import AI.ManyOrbit
public import AI.MomentReturn

/-! Backward transport of arbitrary monomials in a finite list of moments. -/

@[expose] public section
open Filter Topology Kepler.Moving Seam Star
namespace SeamAI
variable {ι : Type} [Fintype ι]

section Jet
variable {K : Type} [Field K] {B : Subfield K} {S : Subring K}
  {X x c : K} {N m d : ℕ} {κ : Type} {g : κ → K}
  {z z' a : ι → K}

/-- Replacing one old factor by a new one decreases the old total degree.
The extra term is a scalar multiple of a Lambert increment of lower degree. -/
private lemma many_jet_inverse (hBS : B.toSubring ≤ S) (hX : X ∈ S)
    (hg : ∀ i, g i ∈ S) (hm : 0 < m) (hc : c ∈ B) (hx : x = X^m*c)
    (hi : (1-x)⁻¹ ∈ S) (hn : 1-x ≠ 0) (ha : ∀ j, a j ∈ B)
    (hstep : ∀ j, z' j = z j + a j * (x/(1-x)))
    (h : ∀ p : ι → ℕ, (∑ i, p i) ≤ d → JetSpan B S X N g (∏ i, z' i ^ p i)) :
    ∀ p : ι → ℕ, (∑ i, p i) ≤ d → JetSpan B S X N g (∏ i, z i ^ p i) := by
  classical
  have one (j : ι) (w : K) (hl : JetSpan B S X N g (z' j * w))
      (hw : JetSpan B S X N g w) : JetSpan B S X N g (z j * w) := by
    have hh := (moment_jet_lambert hBS hX hg hm hc hx hi hn hw).coe_mul hBS (ha j)
    rw [hstep] at hl
    simpa only [add_mul, mul_assoc, add_sub_cancel_right] using hl.sub hh
  let bump := fun (j : ι) (p : ι → ℕ) (i : ι) => p i + if i = j then 1 else 0
  have bs (j : ι) (p : ι → ℕ) : ∑ i, bump j p i = (∑ i, p i) + 1 := by
    simp [bump, Finset.sum_add_distrib]
  have bp (j : ι) (p : ι → ℕ) (z : ι → K) :
      (∏ i, z i ^ bump j p i) = (∏ i, z i ^ p i) * z j := by
    simp only [bump, pow_add, Finset.prod_mul_distrib]
    simp
  have aux (n : ℕ) (u p : ι → ℕ) (hu : (∑ i, u i) = n) (hle : n+(∑ i, p i) ≤ d) :
      JetSpan B S X N g ((∏ i, z i ^ u i) * (∏ i, z' i ^ p i)) := by
    induction n using Nat.strong_induction_on generalizing u p with
    | ind n ih =>
      by_cases h0 : ∀ i, u i = 0
      · simpa only [h0, pow_zero, Finset.prod_const_one, one_mul] using h p (by omega)
      obtain ⟨j,hj⟩ := not_forall.mp h0
      let v := fun i => u i - if i = j then 1 else 0
      have hv : u = bump j v := by
        funext i
        unfold bump v
        split <;> subst_vars <;> omega
      rw [hv, bs] at hu
      have low := ih (∑ i, v i) (by omega) v p rfl (by omega)
      have repl := ih (∑ i, v i) (by omega) v (bump j p) rfl (by rw [bs]; omega)
      rw [bp] at repl
      rw [hv, bp]
      have hz := one j _ (by convert repl using 1; ring) low
      convert hz using 1
      ring
  intro p hp
  simpa using aux _ p (fun _ => 0) rfl (by simpa)

end Jet

variable {E : Subfield ℂ} [NumberField E] {α : E} {u : ℕ → ℕ}
  {A b : ℕ} {U : Ultrafilter ℕ}

theorem many_return (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hab : b < A) (hb : 2 ≤ b)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((A:ℝ)/b)))
    (s : ι → ℕ) {L d N : ℕ} {κ : Type} {f : κ → H U E} (hf : ∀ i, f i ∈ S g E)
    (hjet : ∀ p : ι → ℕ, (∑ i, p i) ≤ d →
      JetSpan (subK g E) (S g E) (scale U α u (b^L)) N f (∏ i, manyZ U α u s L i ^ p i)) :
    ∀ p : ι → ℕ, (∑ i, p i) ≤ d →
      JetSpan (subK g E) (S g E) (scale U α u (b^L)) N f (∏ i, manyZ U α u s 0 i ^ p i) := by
  have hb0 : 0 < b := by omega
  have aux (j : ℕ) (hj : j ≤ L) :
      ∀ p : ι → ℕ, (∑ i, p i) ≤ d →
        JetSpan (subK g E) (S g E) (scale U α u (b^L)) N f (∏ i, manyZ U α u s j i ^ p i) := by
    induction hj using Nat.decreasingInduction with
    | self => exact hjet
    | of_succ j hj ih =>
      obtain ⟨c,hc,_,hx⟩ := grid_atom (L := L) (i := j) g ha hb hl (by omega)
      obtain ⟨hu,hn⟩ := morb_den_unit g ha1 j
      exact many_jet_inverse (B := subK g E) (R_le_S g) (scale_S g ha1 _) hf
        (Nat.mul_pos (pow_pos (hb0.trans hab) _) (pow_pos hb0 _)) hc hx hu hn
        (fun i => momentCoeff_mem g hl (s i) (s i) j 0) (many_step U α u s j) ih
  exact aux 0 (Nat.zero_le _)

end SeamAI
