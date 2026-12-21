module
public import Rows.CompOrbit
public import AI.Projection
public import AI.ManyBasis
public import AI.Collect
public import AI.Obstruction

/-! The finite extension containing all starting prefixes. Adapted from
AI.Projection and AI.All, replacing additive transport by row transport.
No polynomial relation is assumed in the construction of the extension. -/
@[expose] public section
open Filter Topology Seam Kepler.Moving MvPolynomial SeamAI Height
namespace RowAI
noncomputable section
variable {E : Subfield ℂ} [NumberField E] {U : Ultrafilter ℕ} {u : ℕ → ℕ} {α : E}
  {ι : Type} [Fintype ι]

private lemma rows_budget (s : ι → ℕ) (hs : ∀ i, 0 < s i) (t : ℕ) (ht : 0 < t)
    (hheight : ∀ t : ℕ, 0 < t → ∃ C : ℝ, 0 < C ∧ ∀ k,
      logHeight₁ (rowPref α u t k) ≤ C * (u k : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (rowPref α u t k) +
      ∑ i, logHeight₁ (rowPref α u (s i) k) ≤ C * (u k : ℝ) := by
  obtain ⟨A,hA,hY⟩ := hheight t ht
  choose B hB hZ using fun i => hheight (s i) (hs i)
  have hnonneg : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => (hB i).le
  refine ⟨A + ∑ i, B i, add_pos_of_pos_of_nonneg hA hnonneg, fun k => ?_⟩
  rw [add_mul, Finset.sum_mul]
  exact add_le_add (hY k) (Finset.sum_le_sum fun i _ => hZ i k)

def rowGridBase (g : Frame U u) (α : E) (s : ι → ℕ) (q : ℕ) : Subfield (H U E) :=
  Subfield.closure ((baseSet (subK g E) (rowZ U α u s 0) : Set (H U E)) ∪ {scale U α u q})

private lemma row_integral [DecidableEq ι] (g : Frame U u) (ha : α ≠ 0)
    (ha1 : ‖(α:ℂ)‖ < 1)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((3:ℝ)/2)))
    (s : ι → ℕ) (hs : ∀ i, 0 < s i) (t : ℕ) (ht : 0 < t)
    (hheight : ∀ t : ℕ, 0 < t → ∃ C : ℝ, 0 < C ∧ ∀ k,
      logHeight₁ (rowPref α u t k) ≤ C * (u k : ℝ))
    (hbound : ∀ t : ℕ, 0 < t → ∃ C : ℝ, 0 < C ∧ ∀ k,
      ‖((rowPref α u t k : E) : ℂ)‖ ≤ C)
    (hf : FreeSet (subK g E) (S g E) (rowZ U α u s 0))
    (p : MvPolynomial (Option ι) (subK g E)) (hp : p ≠ 0)
    (he : let Z := rowZ U α u (fun o : Option ι => o.elim t s) 0
          ¬ (aeval Z p ≠ 0 ∧ (aeval Z p)⁻¹ ∈ S g E)) :
    ∀ᶠ J in atTop, IsIntegral (rowGridBase (back_frame g J) α s (2^J))
      (Seam.mk (backU U J) (rowPref α u t)) := by
  have hb0 : 0 < (2:ℕ) := by decide
  have hr : 1 < (3:ℝ)/2 := by norm_num
  obtain ⟨W,hW,hcomp⟩ := many_compression ha ha1 (rowPref α u t)
    (fun i => rowPref α u (s i)) (rows_budget s hs t ht hheight)
  let m := Fintype.card ι
  obtain ⟨D,hD,hcard⟩ := many_parameters m W p.totalDegree
  let st := fun o : Option ι => o.elim t s
  have hst (o : Option ι) : 0 < st o := by
    cases o with
    | none => exact ht
    | some i => exact hs i
  filter_upwards [back_many_scaled g hr hl ha (D*W) (fun o => rowPref α u (st o)) p he]
    with J hJ
  let V := backU U J
  let g' := back_frame g J
  let e := backEquiv (E := E) g hr hl J
  let p' := p.map e.toRingHom
  have hp' : p' ≠ 0 := fun h0 => hp (MvPolynomial.map_injective e.toRingHom e.injective
    (h0.trans (map_zero _).symm))
  have hd : p'.totalDegree = p.totalDegree := by
    unfold p' totalDegree
    rw [support_map_of_injective p (f:=e.toRingHom) e.injective]
  have hq := pow_pos hb0 J
  have hx := scale_S g' ha1 (2^J)
  have hk : (subK g' E).toSubring ≤ S g' E := R_le_S g'
  have hN := Nat.mul_pos (Nat.mul_pos hD hW) hq
  obtain ⟨κ,_,f,hsize,hm,hjet⟩ :=
    many_reduce hk hx hN (rowZ_mem g' st hst hbound J) p' hp'
      (back_scale g' ha hq hJ) ((m+1)*D)
  rw [hd,Fintype.card_option,Nat.add_sub_cancel] at hsize
  have hcount : W * Fintype.card κ < D * D ^ m :=
    lt_of_le_of_lt (Nat.mul_le_mul_left W hsize) hcard
  have hret := rowZ_return g' ha ha1 hl st hst hm hjet
  have hcomp' := hcomp D (2^J) hD hq g' f hm hcount
  have hres := back_freeSet g hr hl J (fun i => rowPref α u (s i)) hf
  have hfree := rowZ_transfer g' ha ha1 hl s hs hbound J hres
  have hsol := many_field (M:=D*2^J) (D:=D) (Y:= Seam.mk V (rowPref α u t)) (scale_ne ha (2^J))
    hx (scale_tiny g' ha ha1 hq) hk (rowZ_mem g' s hs hbound 0) hfree
  apply Exists.elim (hcomp' ?_)
  · exact fun c hc => hsol c hc.1 hc.2
  · intro j k
    obtain ⟨a,hle,hprod⟩ := option_product j k (rowZ V α u st 0)
    have hh := hret a hle
    rw [hprod] at hh
    exact hh

/-- Every finite list of row products has a starting frame whose prefixes are
jointly contained in a finite extension of a field with a single scale. -/
theorem rows_rooms [DecidableEq ι] (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hu : StrictMono u) (hu2 : ∀ k, 2 ≤ u k)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((3:ℝ)/2)))
    (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (hheight : ∀ t : ℕ, 0 < t → ∃ C : ℝ, 0 < C ∧ ∀ k,
      logHeight₁ (rowPref α u t k) ≤ C * (u k : ℝ))
    (hbound : ∀ t : ℕ, 0 < t → ∃ C : ℝ, 0 < C ∧ ∀ k,
      ‖((rowPref α u t k : E) : ℂ)‖ ≤ C) :
    ∃ (V : Ultrafilter ℕ) (g' : Frame V u) (J : ℕ),
      Rooms (subK g' E) (S g' E) (scale V α u (2^J))
        (fun i => Seam.mk V (rowPref α u (s i))) := by
  obtain ⟨U,g⟩ := Star.default_frame hu (fun k => lt_of_lt_of_le (by decide : 0 < 2) (hu2 k))
  obtain ⟨I,hI,hdep⟩ := many_basis (subK g E) (S g E) (R_le_S g) (rowZ U α u s 0)
  let s' : I → ℕ := fun i => s i.val
  have hs' (i : I) := hs i.val
  have heach (j : ι) : ∀ᶠ J in atTop,
      IsIntegral (rowGridBase (back_frame g J) α s' (2^J))
        (Seam.mk (backU U J) (rowPref α u (s j))) := by
    obtain ⟨p,hp,he⟩ := hdep j
    apply row_integral g ha ha1 hl s' hs' (s j) (hs j) hheight hbound hI p hp
    have eq : rowZ U α u (fun o : Option I => o.elim (s j) s') 0 =
        (fun o : Option I => o.elim (rowZ U α u s 0 j) (fun i => rowZ U α u s 0 i.val)) := by
      funext i
      cases i <;> rfl
    dsimp only
    rw [eq]
    exact he
  obtain ⟨J,hJ⟩ := (eventually_all.mpr heach).exists
  let g' := back_frame g J
  let V := backU U J
  have hr : 1 < (3:ℝ)/2 := by norm_num
  have hres := back_freeSet g hr hl J (fun i => rowPref α u (s' i)) hI
  have hfree := rowZ_transfer g' ha ha1 hl s' hs' hbound J hres
  let R := baseSet (subK g' E) (rowZ V α u s' 0)
  have hrK : subK g' E ≤ R := fun _ hx => Subfield.subset_closure (Or.inl hx)
  have hrs : R.toSubring ≤ S g' E :=
    baseSet_small (R_le_S g') (rowZ_mem g' s' hs' hbound 0) hfree
  obtain ⟨L,hfin,hL⟩ := collect (rowGridBase g' α s' (2^J)) (rowZ V α u s 0) hJ
  exact ⟨V,g',J,R,hrK,hrs,L,hfin,hL⟩
end
end RowAI
