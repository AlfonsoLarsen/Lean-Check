module
public import AI.BaseField
public import AI.Index
public import AI.Rooms
public import AI.Orbit

/-! A finite prefix field cannot realize a sequence of arbitrarily fine orders. -/
@[expose] public section
open Filter Topology Kepler.Moving Star Seam
namespace SeamAI
noncomputable section
variable {E : Subfield ℂ} [NumberField E] {U : Ultrafilter ℕ} {u : ℕ → ℕ} {α : E}
  {A b : ℕ}

def Rooms {K ι : Type} [Field K] (B : Subfield K) (S : Subring K) (X : K) (Z : ι → K) : Prop :=
  ∃ R : Subfield K, B ≤ R ∧ R.toSubring ≤ S ∧
    ∃ L : IntermediateField (Subfield.closure ((R : Set K) ∪ {X})) K,
      Module.Finite (Subfield.closure ((R : Set K) ∪ {X})) L ∧ ∀ j, Z j ∈ L

/-- The forward direction may supply a different element for every refinement.
The degree on the left is fixed before any refinement is requested. -/
theorem no_room_many {ι : Type} (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hb : 2 ≤ b) (hc : A.Coprime b) (Z : ι → H U E) {m : ℕ}
    (h : Rooms (subK g E) (S g E) (scale U α u (b^m)) Z)
    (hf : ∀ F : Subfield (H U E), subK g E ≤ F →
        (∀ j, Z j ∈ F) →
        ∀ {L : ℕ}, 2 ≤ L → (scale U α u (b^L))^(b^L) ∈ F →
        ∃ y ∈ F, Initial (S g E) (scale U α u (b^L)) (A^L) y) : False := by
  obtain ⟨R,hKR,hrs,T,ht,hZ⟩ := h
  let B := Subfield.closure ((R : Set (H U E)) ∪ {scale U α u (b^m)})
  have hRB : R ≤ B := fun _ hx => Subfield.subset_closure (Or.inl hx)
  have hXB : scale U α u (b^m) ∈ B := Subfield.subset_closure (Or.inr rfl)
  have hBT : B ≤ T.toSubfield := fun x hx => T.algebraMap_mem (⟨x,hx⟩ : B)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Module.finrank B T) (show 1 < b from hb)
  let L := m + (n+2)
  let d := b^(n+2)
  have hL : 2 ≤ L := by unfold L; omega
  have hd : 0 < d := pow_pos (by omega) _
  have he : b^L = b^m*d := pow_add .. 
  have hq : 0 < b^m := pow_pos (by omega) _
  have hN : Module.finrank B T < d := lt_trans hn (Nat.pow_lt_pow_right hb (by omega))
  let X := scale U α u (b^L)
  obtain ⟨c,hcK,hc0,heq⟩ := grid_scale g ha hq hd
  rw [← he] at heq
  have hcs : c ∈ R := hKR hcK
  have hXd : X^d ∈ B := by
    rw [heq] at hXB
    simpa only [mul_div_cancel_right₀ _ hc0] using B.div_mem hXB (hRB hcs)
  have hp : X^(b^L) ∈ T.toSubfield := by
    rw [he, Nat.mul_comm, pow_mul]
    exact hBT (B.pow_mem hXd _)
  obtain ⟨y,hy,hiy⟩ := hf T.toSubfield (hKR.trans (hRB.trans hBT)) hZ hL hp
  have hsub : B ≤ Subfield.closure ((R : Set (H U E)) ∪ {X^d}) := by
    apply Subfield.closure_le.mpr
    rintro x (hx | hx)
    · exact Subfield.subset_closure (Or.inl hx)
    · change x = scale U α u (b^m) at hx
      rw [hx,heq]
      exact Subfield.mul_mem _ (Subfield.subset_closure (Or.inr rfl))
        (Subfield.subset_closure (Or.inl hcs))
  have htiny := scale_tiny g ha ha1 (pow_pos (by omega : 0 < b) L)
  have hs := stable_scale g ha ha1 (pow_pos (by omega : 0 < b) L)
  have hu : X ∈ S g E := scale_S g ha1 _
  have hX : X ≠ 0 := scale_ne ha _
  have hb' := initial_baseField hrs hX hu hs hd
  exact index_not_mem hX hu htiny (hc.symm.pow (n+2) L) hd B
    (fun c hmem => hb' c (hsub hmem)) y hiy T hN hy

theorem no_room (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hb : 2 ≤ b) (hc : A.Coprime b) (Z : Fin 2 → H U E) {m : ℕ}
    (h : Room (subK g E) (S g E) (scale U α u (b^m)) (Z 0) (Z 1))
    (hf : ∀ F : Subfield (H U E), subK g E ≤ F →
        (∀ j, Z j ∈ F) →
        ∀ {L : ℕ}, 2 ≤ L → (scale U α u (b^L))^(b^L) ∈ F →
        ∃ y ∈ F, Initial (S g E) (scale U α u (b^L)) (A^L) y) : False := by
  apply no_room_many g ha ha1 hb hc Z (m := m) _ hf
  obtain ⟨R,hKR,hrs,T,ht,h0,h1⟩ := h
  exact ⟨R,hKR,hrs,T,ht,by intro i; fin_cases i; exact h0; exact h1⟩
end
end SeamAI
