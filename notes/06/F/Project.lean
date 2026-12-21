module
public import F.Center
public import F.WinAll
public import F.Compress

/-! Exact algebraicity of simultaneous prefixes over free residues and one scale. -/

@[expose] public section
namespace Fred
open Seam SeamAI Filter Topology Kepler.Moving Height
variable {ι : Type} [Fintype ι] {E : Subfield ℂ} [NumberField E]
    {α : E} {U : Ultrafilter ℕ} {u : ℕ → ℕ}

theorem project (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    {d : ι → ℕ} {n : ι → ℕ → ℕ} {c : ι → ℕ → E} (hd : ∀ i, 2 ≤ d i)
    (hc : ∀ i, Tendsto (fun k => logHeight₁ (c i k) / (d i:ℝ)^k) atTop (𝓝 0))
    (hn : ∀ i, Tendsto (n i) atTop atTop)
    (hs : ∀ i, Tendsto (fun k => (d i:ℝ)^(n i k) / (u k:ℝ)) atTop (𝓝 1)) :
    ∃ R : Subfield (H U E), subK g E ≤ R ∧ R.toSubring ≤ S g E ∧
      ∀ i, IsIntegral (Subfield.closure ((R : Set (H U E)) ∪ {scale U α u 1}))
        (Z U α (d i) (c i) (n i)) := by
  classical
  let z := fun i => Z U α (d i) (c i) (n i)
  have hz (i) : z i ∈ S g E := Z_mem g ha ha1 (hd i) (hc i) (hn i)
  have hBS : (subK g E).toSubring ≤ S g E := R_le_S g
  obtain ⟨I,hf,ht⟩ := many_basis (subK g E) (S g E) hBS z
  let f := fun i : I => z i.val
  let R := baseSet (subK g E) f
  have hr : subK g E ≤ R := fun _ h => Subfield.subset_closure (Or.inl h)
  refine ⟨R,hr,baseSet_small hBS (fun i => hz i.val) hf,?_⟩
  intro j
  obtain ⟨P,hP,hsmall⟩ := ht j
  let sel := fun i : Option I => i.elim j (fun l => l.val)
  obtain ⟨C,hC,hwin⟩ := all_windows g ha (d := d ∘ sel) (n := n ∘ sel) (c := c ∘ sel)
    (fun i => hd _) (fun i => hc _) (fun i => hn _) (fun i => hs _)
  exact compress g ha ha1 (z j) f (hz j) (fun i => hz i.val) hf P hP
    (amplify g ha ha1 hsmall) (root_integral g ha hr) C hC hwin

end Fred
