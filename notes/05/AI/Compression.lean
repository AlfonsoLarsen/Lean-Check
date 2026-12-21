module

public import AI.Span
public import AI.Budget
public import AI.Small

/-! Convert a dimension drop in the jet of two prefixes into an exact
polynomial relation by the linear height barrier. -/

@[expose] public section
open Height Filter Seam Kepler.Moving
namespace SeamAI
noncomputable section
variable {E : Subfield ℂ} [NumberField E]

theorem compression {α : E} (ha0 : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    {u : ℕ → ℕ} (Y Z : ℕ → E)
    (hy : ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (Y k) + logHeight₁ (Z k) ≤ C * (u k : ℝ)) :
    ∃ W : ℕ, 0 < W ∧ ∀ (D q : ℕ), 0 < D → 0 < q →
      ∀ {U : Ultrafilter ℕ} (g : Frame U u) {κ : Type} [Fintype κ] (f : κ → H U E),
      (∀ i, f i ∈ S g E) → W * Fintype.card κ < D * D →
      (∀ j k : ℕ, j < D → k < D →
        JetSpan (subK g E) (S g E) (scale U α u q) (D*W*q) f
          ((Seam.mk U Y)^j * (Seam.mk U Z)^k)) →
      ∃ c : Fin (D*q) → Fin D → Fin D → subK g E,
      (∃ i j k, c i j k ≠ 0) ∧
      (∑ i, ∑ j, ∑ k, (c i j k : H U E) * (scale U α u q)^i.val *
        (Seam.mk U Y)^j.val * (Seam.mk U Z)^k.val) = 0 := by
  obtain ⟨W,hW⟩ := box_barrier_linear ha0 ha1 Y Z hy
  refine ⟨W+1,Nat.succ_pos _,?_⟩
  intro D q hD hq U g κ _ f hf hcard happ
  have hBS : (subK g E).toSubring ≤ S g E := R_le_S g
  let I := Fin (D*q) × Fin D × Fin D
  let X := scale U α u q
  let v : I → H U E := fun t => X^t.1.val*((Seam.mk U Y)^t.2.1.val*(Seam.mk U Z)^t.2.2.val)
  have hv : ∀ t, JetSpan (subK g E) (S g E) X (D*(W+1)*q) f (v t) :=
    fun t => (happ _ _ t.2.1.isLt t.2.2.isLt).shift hBS (scale_S g ha1 _) hf t.1.val
  have hc : D*(W+1)*q*Fintype.card κ < Fintype.card I := by
    simp only [I, Fintype.card_prod, Fintype.card_fin]
    convert Nat.mul_lt_mul_of_pos_left hcard (Nat.mul_pos hD hq) using 1
    ring
  obtain ⟨a,⟨⟨i,j,k⟩,hne⟩,he⟩ := JetSpan.aux hBS hv hc
  refine ⟨fun i j k => a (i,j,k),⟨i,j,k,hne⟩,?_⟩
  apply hW D (W+1) q hD (Nat.le_succ _) hq g
    (fun i j k => (a (i,j,k) : H U E)) (fun i j k => (a (i,j,k)).property)
  simpa only [I, Fintype.sum_prod_type, v, X, Subfield.smul_def, smul_eq_mul, mul_assoc]
    using he

/-- The one-coordinate version uses the constant coefficient of the second variable. -/
theorem compression_single {α : E} (ha0 : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    {u : ℕ → ℕ} (Y : ℕ → E)
    (hy : ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (Y k) ≤ C * (u k : ℝ)) :
    ∃ W : ℕ, 0 < W ∧ ∀ (D q : ℕ), 0 < D → 0 < q →
      ∀ {U : Ultrafilter ℕ} (g : Frame U u) {κ : Type} [Fintype κ] (f : κ → H U E),
      (∀ i, f i ∈ S g E) → W * Fintype.card κ < D →
      (∀ j : ℕ, j < D → JetSpan (subK g E) (S g E) (scale U α u q) (D*W*q) f
          ((Seam.mk U Y)^j)) →
      ∃ c : Fin (D*q) → Fin D → subK g E,
      (∃ i j, c i j ≠ 0) ∧
      (∑ i, ∑ j, (c i j : H U E) * (scale U α u q)^i.val * (Seam.mk U Y)^j.val) = 0 := by
  obtain ⟨W,hW⟩ := box_barrier_linear ha0 ha1 Y (fun _ => 0)
    (u := u) (by simpa only [logHeight₁_zero, add_zero] using hy)
  refine ⟨W+1,Nat.succ_pos _,?_⟩
  intro D q hD hq U g κ _ f hf hcard happ
  have hBS : (subK g E).toSubring ≤ S g E := R_le_S g
  let I := Fin (D*q) × Fin D
  let X := scale U α u q
  let v : I → H U E := fun t => X^t.1.val*(Seam.mk U Y)^t.2.val
  have hv : ∀ t, JetSpan (subK g E) (S g E) X (D*(W+1)*q) f (v t) :=
    fun t => (happ _ t.2.isLt).shift hBS (scale_S g ha1 _) hf t.1.val
  have hc : D*(W+1)*q*Fintype.card κ < Fintype.card I := by
    simp only [I, Fintype.card_prod, Fintype.card_fin]
    convert Nat.mul_lt_mul_of_pos_left hcard (Nat.mul_pos hD hq) using 1
    ring
  obtain ⟨a,⟨⟨i,j⟩,hne⟩,he⟩ := JetSpan.aux hBS hv hc
  refine ⟨fun i j => a (i,j),⟨i,j,hne⟩,?_⟩
  let P : Fin (D*q) → Fin D → Fin D → H U E :=
    fun i j k => if k = ⟨0,hD⟩ then (a (i,j) : H U E) else 0
  have hp : ∀ i j k, P i j k ∈ R g E := by
    intro i j k
    unfold P
    split
    · exact (a (i,j)).property
    · exact (R g E).zero_mem
  have hr := hW D (W+1) q hD (Nat.le_succ _) hq g P hp
  simp only [P, ite_mul, zero_mul, Fintype.sum_ite_eq', pow_zero, mul_one] at hr
  apply hr
  simpa only [I, Fintype.sum_prod_type, v, X, Subfield.smul_def, smul_eq_mul, mul_assoc]
    using he

end
end SeamAI
