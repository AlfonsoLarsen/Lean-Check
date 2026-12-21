module
public import Rows.Bounds
public import Rows.Defs
public import AI.Obstruction

@[expose] public section
namespace RowAI
open Seam SeamAI Kepler.Moving Filter Topology
noncomputable section

def rowMono (U : Ultrafilter ℕ) {E : Subfield ℂ} (α : E) (u : ℕ → ℕ)
    {ι : Type} [Fintype ι] (s : ι → ℕ) (ν : ι →₀ ℕ) (J : ℕ) : H U E :=
  ∏ i, (Seam.mk U (fun k => rowPref α u (s i) (k+J))) ^ (ν i)

variable {E : Subfield ℂ} {α : E} {u : ℕ → ℕ} {U : Ultrafilter ℕ}
    {ι : Type} [Fintype ι]

/-- All shifted monomials are units of the growth ring, including the empty product. -/
theorem rowMono_unit (g : Frame U u) (ha1 : ‖(α:ℂ)‖ < 1) (hp : ∀ k, 2 ≤ u k)
    (s : ι → ℕ) (hs : ∀ i, 0 < s i) (ν : ι →₀ ℕ) (J : ℕ) :
    rowMono U α u s ν J ∈ S g E ∧ rowMono U α u s ν J ≠ 0 ∧
      (rowMono U α u s ν J)⁻¹ ∈ S g E := by
  have h (i : ι) := Star.unit_lim g
    (v := fun k => rowPref α u (s i) (k+J))
    ((rowPref_tendsto ha1 g.mono hp (hs i)).comp (tendsto_add_atTop_nat J))
    (rowValue_ne ha1 g.mono hp (hs i))
  unfold rowMono
  refine ⟨(S g E).prod_mem fun i _ => (S g E).pow_mem (h i).1 _,
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (h i).2.2), ?_⟩
  rw [← Finset.prod_inv_distrib]
  apply (S g E).prod_mem
  intro i _
  rw [← inv_pow]
  exact (S g E).pow_mem (h i).2.1 _

/-- The two cuts have the same limiting tuple. Evaluating the difference
of its two monomials gives the precision of the earlier cut. -/
theorem rowMono_close (R : Ratio) (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hp : ∀ k, 2 ≤ u k)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((R.p:ℝ)/R.q)))
    (s : ι → ℕ) (hs : ∀ i, 0 < s i) (ν : ι →₀ ℕ) {J j d w : ℕ}
    (hj : J ≤ j) (hd : 0 < d) (hw : (w:ℝ)/d < ((R.p:ℝ)/R.q)^J) :
    Scaled (S g E) (scale U α u d) w
      (rowMono U α u s ν j - rowMono U α u s ν J) := by
  let := signs_charZero U E
  let shiftIndex : Bool → ℕ := fun b => if b then j else J
  have hcut (b : Bool) : (w:ℝ)/d < ((R.p:ℝ)/R.q) ^ shiftIndex b := by
    apply hw.trans_le
    apply pow_le_pow_right₀ R.gt.le
    cases b
    · exact le_rfl
    · exact hj
  let z : Bool × ι → ℕ → E := fun p k => rowPref α u (s p.2) (k + shiftIndex p.1)
  let v : Bool × ι → ℂ := fun p => rowValue α u (s p.2)
  let P : MvPolynomial (Bool × ι) ℚ :=
    (∏ i : ι, (MvPolynomial.X (true,i) : MvPolynomial (Bool × ι) ℚ) ^ ν i) -
    (∏ i : ι, (MvPolynomial.X (false,i) : MvPolynomial (Bool × ι) ℚ) ^ ν i)
  have hP : MvPolynomial.aeval v P = 0 := by
    simp only [P, map_sub, map_prod, map_pow, MvPolynomial.aeval_X, v, sub_self]
  choose C _ hC using fun p : Bool × ι =>
    rowPref_tail_shift ha1 g.mono hp (hs p.2) hl hd (hcut p.1)
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  have hz (p : Bool × ι) : ∀ᶠ k in atTop,
      ‖(z p k : ℂ) - v p‖ ≤ B * ‖(α:ℂ)‖ ^ (u k / d * w) := by
    filter_upwards [hC p] with k hk
    exact hk.trans (mul_le_mul_of_nonneg_right (hB (Set.mem_range_self p)) (by positivity))
  have hc := signs_scaled_limit g ha ha1 hd (z := z) (v := v) (C := B) (w := w) hz P hP
  simp only [P, map_sub, map_prod, map_pow, MvPolynomial.aeval_X] at hc
  exact hc

end
end RowAI
