module
public import Rows.CompJet
public import AI.ManyTransfer

/-! Row prefixes at every shift of a frame, their free projections, and return
of a common monomial box from an endpoint to a starting frame. -/
@[expose] public section
open Kepler.Moving Seam Star SeamAI Filter Topology MvPolynomial
namespace RowAI
noncomputable section
variable {ι : Type} {E : Subfield ℂ} {α : E} {u : ℕ → ℕ} {U : Ultrafilter ℕ}

def rowZ (U : Ultrafilter ℕ) (α : E) (u : ℕ → ℕ) (s : ι → ℕ) (j : ℕ) (i : ι) :
    H U E := Seam.mk U (fun k => rowPref α u (s i) (k+j))

lemma rowZ_step (U : Ultrafilter ℕ) (α : E) (u : ℕ → ℕ) (s : ι → ℕ) (j : ℕ) (i : ι) :
    rowZ U α u s (j+1) i = rowZ U α u s j i *
      rowMask (Seam.mk U (fun _ => α)) (s i) (atom U α u j) := by
  change Seam.mk U _ = Seam.mk U (fun k => rowPref α u (s i) (k+j) *
    rowMask α (s i) (α ^ u (k+j)))
  apply congrArg (Seam.mk U)
  funext k
  rw [← Nat.add_assoc, rowPref, Finset.prod_range_succ]
  rfl

lemma rowZ_mem (g : Frame U u) (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (hb : ∀ t : ℕ, 0 < t → ∃ C : ℝ, 0 < C ∧ ∀ k, ‖((rowPref α u t k : E) : ℂ)‖ ≤ C)
    (j : ℕ) (i : ι) : rowZ U α u s j i ∈ S g E := by
  obtain ⟨C,_,hC⟩ := hb (s i) (hs i)
  exact (mem_S g).mpr (slow_const g C (Eventually.of_forall fun k => hC (k+j)))

private lemma freeSet_close {K : Type} [Field K] {B : Subfield K} {S : Subring K}
    {X : K} {z z' : ι → K} (hBS : B.toSubring ≤ S) (hst : Star.Stable S X)
    (hz : ∀ i, z i ∈ S) (hz' : ∀ i, z' i ∈ S)
    (hd : ∀ i, Scaled S X 1 (z i - z' i)) (hf : FreeSet B S z') :
    FreeSet B S z := by
  have aux (p : MvPolynomial ι B) :
      aeval z p ∈ S ∧ Scaled S X 1 (aeval z p - aeval z' p) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, aeval_C, sub_self]
      exact ⟨hBS c.property, scZero ..⟩
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]
      exact ⟨S.add_mem hp.1 hq.1, scAdd hp.2 hq.2⟩
    | mul_X p i hp =>
      rw [map_mul, map_mul, aeval_X, aeval_X]
      refine ⟨S.mul_mem hp.1 (hz i), ?_⟩
      convert scAdd (scMul hp.2 (hz' i)) (scMul (hd i) hp.1) using 1
      ring
  intro p hp
  exact hst.unit (aux p).2 (hf p hp).2 (hf p hp).1

variable [NumberField E]

lemma rowZ_const (g : Frame U u) (α : E) : Seam.mk U (fun _ => α) ∈ subK g E :=
  (mem_R g).mpr fun _ he => const_bound g _ he

lemma rowZ_transfer (R : Ratio) (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((R.p:ℝ)/R.q)))
    (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (hb : ∀ t : ℕ, 0 < t → ∃ C : ℝ, 0 < C ∧ ∀ k, ‖((rowPref α u t k : E) : ℂ)‖ ≤ C)
    (L : ℕ) (hf : FreeSet (subK g E) (S g E) (rowZ U α u s L)) :
    FreeSet (subK g E) (S g E) (rowZ U α u s 0) := by
  induction L with
  | zero => exact hf
  | succ j ih =>
    apply ih
    obtain ⟨c,hc,_,hx⟩ := grid_atom (A:=R.p) (b:=R.q) (L:=j) (i:=j) g ha R.hq hl le_rfl
    have hst := stable_scale g ha ha1 (d:=R.q^j) (pow_pos R.qpos _)
    have hm : 0 < R.p^j * R.q^(j-j) := Nat.mul_pos (pow_pos R.ppos _) (pow_pos R.qpos _)
    apply freeSet_close (R_le_S g) hst (rowZ_mem g s hs hb j) (rowZ_mem g s hs hb (j+1)) _ hf
    intro i
    rw [rowZ_step]
    have hms := mask_close (B := subK g E) (R_le_S g) (scale_S g ha1 _) hst
      (hs i) hm hc (rowZ_const g α) hx
    convert scMul (scNeg hms) (rowZ_mem g s hs hb j i) using 1
    ring

theorem rowZ_return (R : Ratio) [Fintype ι] (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((R.p:ℝ)/R.q)))
    (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    {L d N : ℕ} {κ : Type} {f : κ → H U E} (hf : ∀ i, f i ∈ S g E)
    (hjet : ∀ p : ι → ℕ, (∑ i, p i) ≤ d →
      JetSpan (subK g E) (S g E) (scale U α u (R.q^L)) N f (∏ i, rowZ U α u s L i ^ p i)) :
    ∀ p : ι → ℕ, (∑ i, p i) ≤ d →
      JetSpan (subK g E) (S g E) (scale U α u (R.q^L)) N f (∏ i, rowZ U α u s 0 i ^ p i) := by
  have aux (j : ℕ) (hj : j ≤ L) :
      ∀ p : ι → ℕ, (∑ i, p i) ≤ d →
        JetSpan (subK g E) (S g E) (scale U α u (R.q^L)) N f (∏ i, rowZ U α u s j i ^ p i) := by
    induction hj using Nat.decreasingInduction with
    | self => exact hjet
    | of_succ j hj ih =>
      obtain ⟨c,hc,_,hx⟩ := grid_atom (A:=R.p) (b:=R.q) (L:=L) (i:=j) g ha R.hq hl (by omega)
      have hst := stable_scale g ha ha1 (d:=R.q^L) (pow_pos R.qpos _)
      intro p hp
      exact transport_row (B := subK g E) (R_le_S g) (scale_S g ha1 _) hst hf
        (m:=R.p^j*R.q^(L-j)) (Nat.mul_pos (pow_pos R.ppos _) (pow_pos R.qpos _)) hc (rowZ_const g α) hx s hs _ _
        (rowZ_step U α u s j) p (ih p hp)
  exact aux 0 (Nat.zero_le _)

end
end RowAI
