module
public import AI.ManyBasis
public import AI.ManyFinish
public import AI.ManyForward
public import AI.ManyNormalize
public import AI.Projection
public import AI.Obstruction
public import AI.Collect

/-! Simultaneous algebraic independence of the countably many Lambert moments.
For every fixed finite list a single re-anchored frame works for all its coordinates. -/
@[expose] public section
open Seam Filter Topology MvPolynomial
namespace SeamAI

theorem many_rooms {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : Subfield ℂ} [NumberField E] {α : E} {u : ℕ → ℕ}
    {s : ι → ℕ} {A b : ℕ} {P : MvPolynomial ι ℚ}
    (h : ManyInput E α u s A b P) :
    ∃ (V : Ultrafilter ℕ) (g' : Frame V u) (J : ℕ),
      Rooms (subK g' E) (S g' E) (scale V α u (b^J)) (manyZ V α u s 0) := by
  obtain ⟨U,g⟩ := Star.default_frame h.hu h.hp
  obtain ⟨I,hI,hdep⟩ := many_basis (subK g E) (S g E) (R_le_S g) (manyZ U α u s 0)
  let s' : I → ℕ := fun i => s i.val
  have heach (j : ι) : ∀ᶠ J in atTop,
      IsIntegral (gridBase (back_frame g J) α s' (b^J))
        (Seam.mk (backU U J) (momPref α u (s j))) := by
    obtain ⟨p,hp,he⟩ := hdep j
    apply projected_integral g h.ha h.ha1 h.hab h.hb h.hl s' (s j) hI p hp
    have eq : manyZ U α u (fun o : Option I => o.elim (s j) s') 0 =
        (fun o : Option I => o.elim (manyZ U α u s 0 j) (fun i => manyZ U α u s 0 i.val)) := by
      funext i
      cases i <;> rfl
    dsimp only
    rw [eq]
    exact he
  obtain ⟨J,hJ⟩ := (eventually_all.mpr heach).exists
  let g' := back_frame g J
  let V := backU U J
  have hb0 : 0 < b := lt_of_lt_of_le (by decide) h.hb
  have hr : 1 < (A:ℝ)/b :=
    (one_lt_div (Nat.cast_pos.mpr hb0)).mpr (by exact_mod_cast h.hab)
  have hres := back_freeSet g hr h.hl J (fun i => momPref α u (s' i)) hI
  have hfree := freeSet_transfer g' h.ha h.ha1 s' J hres
  let R := baseSet (subK g' E) (manyZ V α u s' 0)
  have hrK : subK g' E ≤ R := fun _ hx => Subfield.subset_closure (Or.inl hx)
  have hrs : R.toSubring ≤ S g' E :=
    baseSet_small (R_le_S g') (many_mem g' h.ha h.ha1 s' 0) hfree
  obtain ⟨L,hfin,hL⟩ := collect (gridBase g' α s' (b^J)) (manyZ V α u s 0) hJ
  exact ⟨V,g',J,R,hrK,hrs,L,hfin,hL⟩

theorem many_core : ManyCore := by
  intro ι _ _ _ E _ α u s A b P h
  obtain ⟨U,g,m,he⟩ := many_rooms h
  exact no_room_many g h.ha h.ha1 h.hb h.hc (manyZ U α u s 0) he
    (fun F hf hz _ hl hp => many_forward h g F hf hz hl hp)

/-- Joint independence including the unweighted sum (index zero). -/
theorem lambert_moments_algebraic_independent {α : ℂ} {u : ℕ → ℕ}
    (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun s : ℕ => ∑' k, (u k : ℂ)^s * (α ^ u k / (1 - α ^ u k))) :=
  all_of_core many_core ha ha0 ha1 hu hp r hr hn hl

/-- The three affine normalizations in a single independence assertion. -/
theorem lacPQR_algebraic_independent {α : ℂ} {u : ℕ → ℕ}
    (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) ![lacP α u, lacQ α u, lacR α u] :=
  normalized_of_all (all_of_core many_core ha ha0 ha1 hu hp r hr hn hl)
end SeamAI
