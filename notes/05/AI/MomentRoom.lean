module
public import AI.Back
public import AI.ReduceDouble
public import AI.Reduce
public import AI.Rooms
public import AI.MomentReturn
public import AI.Compression
public import AI.MomentTails

/-! Two moving Lambert moments. A free residual coordinate only requires
one relation at the limit. In residual dimension zero both witnesses are
pulled back together before the two single-coordinate compressions. -/

@[expose] public section
open Seam Kepler.Moving Filter MvPolynomial Height
namespace SeamAI
noncomputable section
variable {E : Subfield ℂ} [NumberField E] {α : E} {u : ℕ → ℕ}
  {s t A b : ℕ} {F : MvPolynomial (Fin 2) ℚ} {U : Ultrafilter ℕ}

private lemma moment_back_scale (g : Frame U u) (ha : α ≠ 0)
    {q W : ℕ} (hq : 0 < q) {x : H U E} (hx : Scaled (S g E) (scale U α u 1) W x) :
    Scaled (S g E) (scale U α u q) (W*q) x := by
  obtain ⟨c,hc,_,he⟩ := grid_scale g ha Nat.one_pos hq
  rw [one_mul] at he
  obtain ⟨v,hv,hx'⟩ := hx
  rw [he,mul_pow, ← pow_mul, Nat.mul_comm q, mul_assoc] at hx'
  exact ⟨_, (S g E).mul_mem ((S g E).pow_mem (R_le_S g hc) W) hv, hx'⟩

theorem moment_dependent_room (h : MInput E α u s t A b F) (g : Frame U u)
    (hy : ¬ Free (subK g E) (S g E) (morb U α u s t 0 0))
    (hz : ¬ Free (subK g E) (S g E) (morb U α u s t 0 1)) :
    ∃ (U' : Ultrafilter ℕ) (g' : Frame U' u) (L : ℕ),
      Room (subK g' E) (S g' E) (scale U' α u (b^L))
        (morb U' α u s t 0 0) (morb U' α u s t 0 1) := by
  obtain ⟨p,hp⟩ := not_forall.mp hy
  obtain ⟨hp,hy'⟩ := not_imp.mp hp
  obtain ⟨v,ht⟩ := not_forall.mp hz
  obtain ⟨ht,hz'⟩ := not_imp.mp ht
  have hb0 : 0 < b := lt_of_lt_of_le (by decide : 0 < 2) h.hb
  have hr : 1 < (A:ℝ) / b :=
    (one_lt_div (Nat.cast_pos.mpr hb0)).mpr (by exact_mod_cast h.hab)
  let Y (i : Fin 2) (k : ℕ) := momZ α u s t k i
  obtain ⟨C,hC,hb⟩ := momZ_budget α s t h.hu h.hp hr h.hl
  have hb₀ (k : ℕ) : logHeight₁ (Y 0 k) ≤ C * (u k : ℝ) :=
    (le_add_of_nonneg_right (zero_le_logHeight₁ _)).trans (hb k)
  have hb₁ (k : ℕ) : logHeight₁ (Y 1 k) ≤ C * (u k : ℝ) :=
    (le_add_of_nonneg_left (zero_le_logHeight₁ _)).trans (hb k)
  obtain ⟨W₁,hW₁,h₁⟩ := compression_single (u := u) h.ha h.ha1 (Y 0) ⟨C,hC,hb₀⟩
  obtain ⟨W₂,hW₂,h₂⟩ := compression_single (u := u) h.ha h.ha1 (Y 1) ⟨C,hC,hb₁⟩
  let D := (W₁+W₂) * (p.natDegree * v.natDegree) + 1
  have hD : 0 < D := Nat.succ_pos _
  obtain ⟨L,hL⟩ := back_polynomials g (Y 0) (Y 1) p v hp ht hy' hz' h.ha hr h.hl
    (D*(W₁+W₂))
  obtain ⟨U',g',p',v',hp',ht',hd₁,hd₂,hy₁,hz₁⟩ := hL L le_rfl
  have hq := pow_pos hb0 L
  have hX := scale_S g' h.ha1 (b^L)
  have hB : (subK g' E).toSubring ≤ S g' E := R_le_S g'
  let κ := Fin p'.natDegree × Fin v'.natDegree
  have hjet (W : ℕ) (hW : 0 < W) (hw : W ≤ W₁+W₂) :
      ∃ f : κ → H U' E, (∀ i, f i ∈ S g' E) ∧ W * Fintype.card κ < D ∧
        ∀ j k : ℕ, j+k ≤ D →
          JetSpan (subK g' E) (S g' E) (scale U' α u (b^L)) (D*W*b^L) f
            (morb U' α u s t 0 0 ^ j * morb U' α u s t 0 1 ^ k) := by
    have hN := Nat.mul_pos (Nat.mul_pos hD hW) hq
    have hle : D*W*b^L ≤ D*(W₁+W₂)*b^L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left D hw)
    obtain ⟨f,hf,hjet⟩ := reduce_double hB hX (morb_mem g' h.ha h.ha1 s t L 0)
      (morb_mem g' h.ha h.ha1 s t L 1) hN hp' ht'
      ((moment_back_scale g' h.ha hq hy₁).weaken hX hle)
      ((moment_back_scale g' h.ha hq hz₁).weaken hX hle)
    refine ⟨f,hf,?_,moment_return h g' hf (L := L) (fun i j _ => hjet i j)⟩
    simp only [κ,Fintype.card_prod,Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul hw (Nat.mul_le_mul hd₁ hd₂))
  obtain ⟨f₁,hf₁,hc₁,hj₁⟩ := hjet W₁ hW₁ (Nat.le_add_right _ _)
  obtain ⟨f₂,hf₂,hc₂,hj₂⟩ := hjet W₂ hW₂ (Nat.le_add_left _ _)
  have he₁ := h₁ D (b^L) hD hq g' f₁ hf₁ hc₁ (fun j hj => by
    simpa only [pow_zero,mul_one,morb,Y,Nat.add_zero] using hj₁ j 0 (by omega))
  have he₂ := h₂ D (b^L) hD hq g' f₂ hf₂ hc₂ (fun j hj => by
    simpa only [pow_zero,one_mul,morb,Y,Nat.add_zero] using hj₂ 0 j (by omega))
  exact ⟨U',g',L,room_double hB (scale_ne h.ha _) hX (scale_tiny g' h.ha h.ha1 hq) he₁ he₂⟩

private theorem moment_strip_parameters (W r : ℕ) :
    ∃ D : ℕ, 0 < D ∧ W * (r * (2*D+1)) < D * D := by
  let D := 3*(W*r)+1
  have hD : 0 < D := Nat.succ_pos _
  refine ⟨D,hD,?_⟩
  calc
    W * (r * (2*D+1)) ≤ W * (r * (3*D)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 3*(W*r)*D := by ring
    _ < D*D := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hD

theorem moment_free_room (h : MInput E α u s t A b F) (g : Frame U u)
    (hv : Free (subK g E) (S g E) (morb U α u s t 0 0) ∨
      Free (subK g E) (S g E) (morb U α u s t 0 1)) :
    ∃ L : ℕ, Room (subK g E) (S g E) (scale U α u (b^L))
      (morb U α u s t 0 0) (morb U α u s t 0 1) := by
  let _ := signs_charZero U E
  have hb0 : 0 < b := lt_of_lt_of_le (by decide : 0 < 2) h.hb
  have hr : 1 < (A : ℝ)/b := by
    rw [one_lt_div (Nat.cast_pos.mpr hb0)]
    exact_mod_cast h.hab
  let Y := fun j k => momZ α u s t k j
  obtain ⟨W,_,hcomp⟩ := compression h.ha h.ha1 (Y 0) (Y 1)
    (momZ_budget α s t h.hu h.hp hr h.hl)
  obtain ⟨D,hD,hcard⟩ := moment_strip_parameters W F.totalDegree
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (↑(D*W : ℕ) : ℝ) hr
  have hq := pow_pos hb0 L
  have hw : (↑(D*W*b^L : ℕ) : ℝ) / (b^L : ℕ) < ((A:ℝ)/b)^L := by
    rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hq.ne')]
    exact hL
  obtain ⟨C,_,hC⟩ := momZ_tail_shift h.ha h.ha1 h.hu h.hp h.hl hq hw s t
  let z := fun j k => momZ α u s t (k+L) j
  have hz := signs_scaled_limit g h.ha h.ha1 (w := D*W*b^L) (z := z) (C := C) hq
    (fun j => hC.mono fun k hk => hk j) F h.hF
  have hz' : Scaled (S g E) (scale U α u (b^L)) (D*W*b^L)
      (aeval ![morb U α u s t L 0, morb U α u s t L 1] F) := by
    rw [show ![morb U α u s t L 0, morb U α u s t L 1] = (fun j => Seam.mk U (z j))
        by funext j; fin_cases j <;> rfl]
    exact hz
  have hBS : (subK g E).toSubring ≤ S g E := R_le_S g
  have hmem := morb_mem g h.ha h.ha1 s t
  obtain ⟨a,c,hdeg,hstrip⟩ := strip_reduce (hmem L 0) (hmem L 1) F h.hF0 hz'
    (subK g E) hBS (2*D)
  have hf := strip_mem (hmem L 0) (hmem L 1) a c (2*D)
  have hj := moment_return h g hf hstrip
  have hc : W * Fintype.card ((Fin a × Fin (2*D+1)) ⊕ (Fin (2*D+1) × Fin c)) < D*D := by
    rw [strip_card]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left W (Nat.mul_le_mul_right _ hdeg)) hcard
  have he := hcomp D (b^L) hD hq g _ hf hc (fun p q hp hq' => hj p q (by omega))
  exact ⟨L, room_free (scale_ne h.ha _) (scale_S g h.ha1 _) (scale_tiny g h.ha h.ha1 hq)
    (hmem 0 0) (hmem 0 1) hBS hv he⟩

end
end SeamAI
