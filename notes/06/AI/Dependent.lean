module
public import AI.Back
public import AI.ReduceDouble
public import AI.Rooms
public import AI.Return
public import AI.Compression

/-! The residual dimension-zero branch. Both witnesses are transported
backwards by the same number of steps and compressed separately. -/

@[expose] public section
open Seam Filter Height Kepler.Moving
namespace SeamAI

variable {E : Subfield ℂ} [NumberField E] {α : E} {u : ℕ → ℕ}
  {σ : ℕ → E} {A b : ℕ} {F : MvPolynomial (Fin 2) ℚ} {U : Ultrafilter ℕ}

lemma back_scale (g : Frame U u) (ha : α ≠ 0)
    {q W : ℕ} (hq : 0 < q) {x : H U E} (hx : Scaled (S g E) (scale U α u 1) W x) :
    Scaled (S g E) (scale U α u q) (W*q) x := by
  obtain ⟨c,hc,_,he⟩ := grid_scale g ha Nat.one_pos hq
  rw [one_mul] at he
  obtain ⟨v,hv,hx'⟩ := hx
  rw [he,mul_pow, ← pow_mul, Nat.mul_comm q, mul_assoc] at hx'
  exact ⟨_, (S g E).mul_mem ((S g E).pow_mem (R_le_S g hc) W) hv, hx'⟩

theorem dependent_room (h : Input E α u σ A b F) (g : Frame U u)
    (hy : ¬ Free (subK g E) (S g E) (orbit U α u σ 0 0))
    (hz : ¬ Free (subK g E) (S g E) (orbit U α u σ 0 1)) :
    ∃ (U' : Ultrafilter ℕ) (g' : Frame U' u) (L : ℕ),
      Room (subK g' E) (S g' E) (scale U' α u (b^L))
        (orbit U' α u σ 0 0) (orbit U' α u σ 0 1) := by
  obtain ⟨p,hp⟩ := not_forall.mp hy
  obtain ⟨hp,hy'⟩ := not_imp.mp hp
  obtain ⟨t,ht⟩ := not_forall.mp hz
  obtain ⟨ht,hz'⟩ := not_imp.mp ht
  have hb0 : 0 < b := lt_of_lt_of_le (by decide : 0 < 2) h.hb
  have hr : 1 < (A:ℝ) / b :=
    (one_lt_div (Nat.cast_pos.mpr hb0)).mpr (by exact_mod_cast h.hab)
  let Y (i : Fin 2) (k : ℕ) := prefZ α u σ k i
  obtain ⟨C,hC,hb⟩ := prefZ_budget α h.hs h.hu h.hp hr h.hl
  have hb₀ (k : ℕ) : logHeight₁ (Y 0 k) ≤ C * (u k : ℝ) :=
    (le_add_of_nonneg_right (zero_le_logHeight₁ _)).trans (hb k)
  have hb₁ (k : ℕ) : logHeight₁ (Y 1 k) ≤ C * (u k : ℝ) :=
    (le_add_of_nonneg_left (zero_le_logHeight₁ _)).trans (hb k)
  obtain ⟨W₁,hW₁,h₁⟩ := compression_single (u := u) h.ha h.ha1 (Y 0) ⟨C,hC,hb₀⟩
  obtain ⟨W₂,hW₂,h₂⟩ := compression_single (u := u) h.ha h.ha1 (Y 1) ⟨C,hC,hb₁⟩
  let D := (W₁+W₂) * (p.natDegree * t.natDegree) + 1
  have hD : 0 < D := Nat.succ_pos _
  obtain ⟨L,hL⟩ := back_polynomials g (Y 0) (Y 1) p t hp ht hy' hz' h.ha hr h.hl
    (D*(W₁+W₂))
  obtain ⟨U',g',p',t',hp',ht',hd₁,hd₂,hy₁,hz₁⟩ := hL L le_rfl
  have hq := pow_pos hb0 L
  have hX := scale_S g' h.ha1 (b^L)
  have hB : (subK g' E).toSubring ≤ S g' E := R_le_S g'
  let κ := Fin p'.natDegree × Fin t'.natDegree
  have hjet (W : ℕ) (hW : 0 < W) (hw : W ≤ W₁+W₂) :
      ∃ f : κ → H U' E, (∀ i, f i ∈ S g' E) ∧ W * Fintype.card κ < D ∧
        ∀ j k : ℕ, j+k ≤ D →
          JetSpan (subK g' E) (S g' E) (scale U' α u (b^L)) (D*W*b^L) f
            (orbit U' α u σ 0 0 ^ j * orbit U' α u σ 0 1 ^ k) := by
    have hN := Nat.mul_pos (Nat.mul_pos hD hW) hq
    have hle : D*W*b^L ≤ D*(W₁+W₂)*b^L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left D hw)
    obtain ⟨f,hf,hjet⟩ := reduce_double hB hX (orbit_mem g' h.ha1 h.hs L 0)
      (orbit_mem g' h.ha1 h.hs L 1) hN hp' ht'
      ((back_scale g' h.ha hq hy₁).weaken hX hle)
      ((back_scale g' h.ha hq hz₁).weaken hX hle)
    refine ⟨f,hf,?_,jet_return h g' hf (L := L) (fun i j _ => hjet i j)⟩
    simp only [κ,Fintype.card_prod,Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul hw (Nat.mul_le_mul hd₁ hd₂))
  obtain ⟨f₁,hf₁,hc₁,hj₁⟩ := hjet W₁ hW₁ (Nat.le_add_right _ _)
  obtain ⟨f₂,hf₂,hc₂,hj₂⟩ := hjet W₂ hW₂ (Nat.le_add_left _ _)
  have he₁ := h₁ D (b^L) hD hq g' f₁ hf₁ hc₁ (fun j hj => by
    simpa only [pow_zero,mul_one,orbit,Y,Nat.add_zero] using hj₁ j 0 (by omega))
  have he₂ := h₂ D (b^L) hD hq g' f₂ hf₂ hc₂ (fun j hj => by
    simpa only [pow_zero,one_mul,orbit,Y,Nat.add_zero] using hj₂ 0 j (by omega))
  exact ⟨U',g',L,room_double hB (scale_ne h.ha _) hX (scale_tiny g' h.ha h.ha1 hq) he₁ he₂⟩

end SeamAI
