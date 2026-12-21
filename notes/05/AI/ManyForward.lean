module
public import AI.Orbit
public import AI.ManyData
public import AI.ManyLead
public import AI.ManyDetect
public import AI.ManyLimit

/-! The starting prefix plus a coarse atom force successively finer orders. -/
@[expose] public section
open Filter Topology Kepler.Moving Star MvPolynomial Seam
namespace SeamAI
noncomputable section
variable {E : Subfield ℂ} [NumberField E] {U : Ultrafilter ℕ} {u : ℕ → ℕ} {α : E}
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {s : ι → ℕ} {A b : ℕ} {P : MvPolynomial ι ℚ}

theorem many_forward (h : ManyInput E α u s A b P) (g : Frame U u)
    (F : Subfield (H U E)) (hK : subK g E ≤ F)
    (hZ : ∀ j, manyZ U α u s 0 j ∈ F)
    {L : ℕ} (hL : 2 ≤ L) (hpow : (scale U α u (b^L))^(b^L) ∈ F) :
    ∃ y ∈ F, Initial (S g E) (scale U α u (b^L)) (A^L) y := by
  let := signs_charZero U E
  let X := scale U α u (b^L)
  let C := near F (S g E) X
  let Z := manyZ U α u s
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
    let coeff := fun j => momentCoeff U E u (s j) (s j) i 0
    have hcoeff (j) : coeff j ∈ C := by
      have hb' := momentCoeff_mem (E:=E) g h.hl (s j) (s j) i 0
      exact near_mem (hK hb') (hsK hb')
    obtain ⟨hg0,hg⟩ := many_lead g h.hl h.hs i
      (z := fun j k => momPref α u (s j) (k+i))
      (v := fun j => moment (α:ℂ) u (s j))
      (fun j => (momPref_limit h.ha h.ha1 h.hu h.hp (s j)).comp (tendsto_add_atTop_nat i))
      P h.hder
    have hsmall : Scaled (S g E) X (w+1) (aeval (Z (i+1)) P) :=
      many_scaled g h.ha h.ha1 h.hl s hq (fine_gap h.hab h.hb hL hi) P h.hF
    obtain ⟨hinv,hne⟩ := morb_den_unit g h.ha1 i
    have hy : atom U α u i ∈ C :=
      decode_many hu (scale_ne h.ha _) hs hq hn hw ix hp ht hzi hcoeff
        (fun j => moment_step_error hu hw ix hinv hne (hcoeff j).1 (many_step U α u s i j))
        P hsmall hg0 hg
    refine ⟨hy,fun j => ?_⟩
    unfold Z
    rw [many_step,div_eq_mul_inv]
    exact C.add_mem (hzi j) (C.mul_mem (hcoeff j) (C.mul_mem hy
      (near_inv hs hu (C.sub_mem C.one_mem hy) hne hinv)))
  have hz (i : ℕ) (hi : i ≤ L) : ∀ j, Z i j ∈ C := by
    induction i with
    | zero => exact fun j => near_mem (hZ j) (many_mem g h.ha h.ha1 s 0 j)
    | succ i ih => exact (step i (by omega) (ih (by omega))).2
  have hy := (step L le_rfl (hz L le_rfl)).1
  apply near_initial hu hy
  obtain ⟨c,hc,hc0,he⟩ := grid_atom g h.ha h.hb h.hl (le_refl L)
  rw [Nat.sub_self, pow_zero, mul_one] at he
  exact ⟨c,hsK hc,hc0,hsK ((subK g E).inv_mem hc),0,(S g E).zero_mem,
    by rw [mul_zero,add_zero]; exact he⟩

end
end SeamAI
