module
public import AI.Orbit
public import AI.Data

/-! The starting prefix plus a coarse atom force successively finer orders. -/
@[expose] public section
open Filter Topology Kepler.Moving Star MvPolynomial Seam
namespace SeamAI
noncomputable section
variable {E : Subfield ℂ} [NumberField E] {U : Ultrafilter ℕ} {u : ℕ → ℕ} {α : E}
  {σ : ℕ → E} {A b : ℕ} {P : MvPolynomial (Fin 2) ℚ}

theorem forward (h : Input E α u σ A b P) (g : Frame U u)
    (F : Subfield (H U E)) (hK : subK g E ≤ F)
    (hZ : ∀ j, orbit U α u σ 0 j ∈ F)
    {L : ℕ} (hL : 2 ≤ L) (hpow : (scale U α u (b^L))^(b^L) ∈ F) :
    ∃ y ∈ F, Initial (S g E) (scale U α u (b^L)) (A^L) y := by
  let := signs_charZero U E
  let X := scale U α u (b^L)
  let C := near F (S g E) X
  let Z := orbit U α u σ
  have hb0 : 0 < b := lt_of_lt_of_le (by decide) h.hb
  have hA0 := lt_trans hb0 h.hab
  have hq := pow_pos hb0 L
  have hu : X ∈ S g E := scale_S g h.ha1 _
  have hs : Stable (S g E) X := stable_scale g h.ha h.ha1 hq
  have hsK : (subK g E).toSubring ≤ S g E := R_le_S g
  have ht : ∀ c : ℚ, algebraMap ℚ (H U E) c ∈ C := by
    intro c
    have hr : algebraMap ℚ (H U E) c ∈ subK g E := by
      have he : algebraMap ℚ (H U E) c = ((c : subK g E) : H U E) := by
        rw [eq_ratCast]; exact (map_ratCast (subK g E).subtype c).symm
      rw [he]
      exact Subtype.property _
    exact near_mem (hK hr) (hsK hr)
  have hn : (↑(b^L:ℕ):H U E)⁻¹ ∈ S g E :=
    hsK ((subK g E).inv_mem (nat_mem (subK g E).toSubring _))
  have step (i : ℕ) (hi : i ≤ L) (hzi : ∀ j, Z i j ∈ C) :
      atom U α u i ∈ C ∧ ∀ j, Z (i+1) j ∈ C := by
    let w := A^i * b^(L-i)
    have hw : 0 < w := Nat.mul_pos (pow_pos hA0 _) (pow_pos hb0 _)
    obtain ⟨c,hc,hc0,he⟩ := grid_atom g h.ha h.hb h.hl hi
    have ix : Initial (S g E) X w (atom U α u i) :=
      ⟨c,hsK hc,hc0,hsK ((subK g E).inv_mem hc),0,(S g E).zero_mem,
        by rw [mul_zero,add_zero]; exact he⟩
    have hp : (atom U α u i)^(b^L) ∈ F := by
      rw [he,mul_pow, ← pow_mul, Nat.mul_comm _ (b^L),pow_mul]
      exact F.mul_mem (F.pow_mem hpow _) (F.pow_mem (hK hc) _)
    obtain ⟨t,hstep⟩ := orbit_step U α u h.hs i
    obtain ⟨_,hg,hg0⟩ := signs_unit_limit g (z := fun j k => prefZ α u σ (k+i) j)
      (v := signsUV (α:ℂ) u (fun j => (σ j:ℂ)))
      (fun j => (prefZ_limit h.ha1 h.hu h.hs j).comp (tendsto_add_atTop_nat i))
      (pderiv t P) (h.hder t)
    obtain ⟨M,_,hMt⟩ := prefZ_tail_shift h.ha1 h.hu h.hs h.hp h.hl hq
      (fine_gap h.hab h.hb hL hi)
    have hsmall : Scaled (S g E) X (w+1) (aeval (Z (i+1)) P) :=
      signs_scaled_limit g h.ha h.ha1 hq (z:= fun j k => prefZ α u σ (k+(i+1)) j)
        (C:=M) (fun j => hMt.mono fun k hk => hk j) P h.hF
    obtain ⟨hci,hc0'⟩ := orbit_unit g h.ha1 σ i
    have hy : atom U α u i ∈ C :=
      decode_two hu (scale_ne h.ha _) hs hq hn hw ix hp ht hzi
        (C.add_mem (hzi 0) (hzi 1)) hc0' hci t hstep P hsmall hg0 hg
    refine ⟨hy,fun j => ?_⟩
    unfold Z
    rw [hstep]
    refine C.add_mem (hzi j) ?_
    split
    · exact C.mul_mem (C.add_mem (hzi 0) (hzi 1)) hy
    · exact C.zero_mem
  have hz (i : ℕ) (hi : i ≤ L) : ∀ j, Z i j ∈ C := by
    induction i with
    | zero => exact fun j => near_mem (hZ j) (orbit_mem g h.ha1 h.hs 0 j)
    | succ i ih => exact (step i (by omega) (ih (by omega))).2
  have hy := (step L le_rfl (hz L le_rfl)).1
  apply near_initial hu hy
  obtain ⟨c,hc,hc0,he⟩ := grid_atom g h.ha h.hb h.hl (le_refl L)
  rw [Nat.sub_self, pow_zero, mul_one] at he
  exact ⟨c,hsK hc,hc0,hsK ((subK g E).inv_mem hc),0,(S g E).zero_mem,
    by rw [mul_zero,add_zero]; exact he⟩
end
end SeamAI
