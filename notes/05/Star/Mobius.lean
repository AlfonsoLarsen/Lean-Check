module
public import Star.GridStable
public import Star.Window

/-! Backward propagation of an exposed term along a chain of homographies.
The determinant and the denominator need nonzero limits only on the chosen
complex branch. No hypothesis controls the other embeddings separately. -/
@[expose] public section
open Seam Filter Topology Kepler.Moving Height
namespace Star
noncomputable section
variable {E : Subfield ℂ} [NumberField E] {u : ℕ → ℕ}
  {α : E} {a b : ℕ} {c δ τ : ℂ}

/-- Approximation of a coefficient at any retained row of the window. -/
def OnGrid (u : ℕ → ℕ) (α : E) (b : ℕ) (A : ℕ → E) : Prop :=
  ∀ {U : Ultrafilter ℕ} (g : Frame U u) (L j : ℕ), j ≤ L →
    Row g α b L j → ∀ n, Approx (R g E) (S g E) (scale U α u (b^(L+1))) b n
      (Seam.mk U (fun k => A (k+j)))

/-- The linear-height budget is incompatible with a homographic tail,
provided the first omitted coordinate remains visible. -/
theorem mobius_escape (hab : b < a) (hb : 2 ≤ b) (hc : a.Coprime b)
    (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (Y A B C D : ℕ → E)
    (hrec : ∀ k, Y k = (A k * Y (k+1) + B k) / (C k * Y (k+1) + D k))
    (hy : ∃ H : ℝ, 0 < H ∧ ∀ k, logHeight₁ (Y k) ≤ H * (u k : ℝ))
    (hlim : Tendsto (fun k => ((Y k / α^(u k) : E) : ℂ)) atTop (𝓝 c))
    (h0 : c ≠ 0)
    (hd : Tendsto (fun k => ((A k * D k - B k * C k : E) : ℂ)) atTop (𝓝 δ))
    (hd0 : δ ≠ 0)
    (ht : Tendsto (fun k => ((C k * Y (k+1) + D k : E) : ℂ)) atTop (𝓝 τ))
    (ht0 : τ ≠ 0)
    (hA : OnGrid u α b A) (hB : OnGrid u α b B)
    (hC : OnGrid u α b C) (hD : OnGrid u α b D) : False := by
  apply geom_escape hab hb hc hu hp hl ha ha1 Y hy
  intro U g L hw hi
  refine ⟨0, dvd_zero _, ?_⟩
  rw [zero_add]
  let T := scale U α u (b^(L+1))
  let W := a^(L+1)
  let V := fun (Z : ℕ → E) i => Seam.mk U (fun k => Z (k+i))
  have hT : T ∈ S g E := scale_S g ha1 _
  have hb' : 0 < b := by omega
  have hstab : Stable (S g E) T := stable_scale g ha ha1 (pow_pos hb' _)
  have hW : 0 < W := pow_pos (by omega) _
  have aux (i : ℕ) (h : i ≤ L+1) : Open (R g E) (S g E) T b W (V Y i) := by
    induction h using Nat.decreasingInduction with
    | self =>
      refine ⟨0, Approx.zero, ?_⟩
      rw [sub_zero]
      exact initial_ratio g (y := fun k => Y (k+(L+1)))
        (x := fun k => α ^ u (k+(L+1)))
        (hlim.comp (tendsto_add_atTop_nat _)) h0
        (fun k => pow_ne_zero _ ha) (first_next g (hi (L+1) le_rfl))
    | of_succ i h ih =>
      have hstep : V Y i = (V A i * V Y (i+1) + V B i) /
          (V C i * V Y (i+1) + V D i) := by
        have e : (fun k => Y (k+i)) =
            fun k => (A (k+i) * Y (k+(i+1)) + B (k+i)) /
              (C (k+i) * Y (k+(i+1)) + D (k+i)) := by
          funext k
          simpa only [Nat.add_assoc] using hrec (k+i)
        exact congrArg (Seam.mk U) e
      have hi' : i ≤ L := by omega
      obtain ⟨_,hdi,hdn⟩ := unit_lim g
        (v := fun k => A (k+i) * D (k+i) - B (k+i) * C (k+i))
        (hd.comp (tendsto_add_atTop_nat i)) hd0
      have hf : Tendsto (fun k => ((C (k+i) * Y (k+(i+1)) + D (k+i) : E) : ℂ))
          atTop (𝓝 τ) := by
        simpa only [Function.comp_def, Nat.add_assoc] using ht.comp (tendsto_add_atTop_nat i)
      obtain ⟨_,hti,htn⟩ := unit_lim g (v := fun k => C (k+i) * Y (k+(i+1)) + D (k+i)) hf ht0
      rw [hstep]
      exact ih.mobius (hA g L i hi' (hw i hi') _) (hB g L i hi' (hw i hi') _)
        (hC g L i hi' (hw i hi') _) (hD g L i hi' (hw i hi') _)
        (R_le_S g) hT hb' hW (fun _ => inv_R g) hstab hdi hdn hti htn
  exact (aux 0 (Nat.zero_le _)).finish hT

end
end Star
