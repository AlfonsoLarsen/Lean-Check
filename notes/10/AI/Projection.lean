module
public import AI.ManyBack
public import AI.ManyCompression
public import AI.ManyField
public import AI.ManyReturn
public import AI.ManyReduce
public import AI.ManyTransfer
public import AI.Count
public import AI.Dependent

/-! Each coordinate outside the free set separately yields a finite extension.
All such compressions are valid at every sufficiently large backward shift. -/
@[expose] public section
open Filter Topology Seam Kepler.Moving MvPolynomial
namespace SeamAI
noncomputable section

variable {E : Subfield ℂ} [NumberField E] {U : Ultrafilter ℕ} {u : ℕ → ℕ} {α : E}
  {A b : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

def gridBase (g : Frame U u) (α : E) (s : ι → ℕ) (q : ℕ) : Subfield (H U E) :=
  Subfield.closure ((baseSet (subK g E) (manyZ U α u s 0) : Set (H U E)) ∪ {scale U α u q})

lemma projected_integral (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hab : b < A) (hb : 2 ≤ b)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 ((A:ℝ)/b)))
    (s : ι → ℕ) (t : ℕ) (hf : FreeSet (subK g E) (S g E) (manyZ U α u s 0))
    (p : MvPolynomial (Option ι) (subK g E)) (hp : p ≠ 0)
    (he : let Z := manyZ U α u (fun o : Option ι => o.elim t s) 0
          ¬ (aeval Z p ≠ 0 ∧ (aeval Z p)⁻¹ ∈ S g E)) :
    ∀ᶠ J in atTop, IsIntegral (gridBase (back_frame g J) α s (b^J))
      (Seam.mk (backU U J) (momPref α u t)) := by
  have hb0 : 0 < b := by omega
  have hr : 1 < (A:ℝ)/b :=
    (one_lt_div (Nat.cast_pos.mpr hb0)).mpr (by exact_mod_cast hab)
  obtain ⟨W,hW,hcomp⟩ := many_compression ha ha1 (momPref α u t)
    (fun i => momPref α u (s i)) (option_budget α s t g.mono g.pos hr hl)
  let m := Fintype.card ι
  obtain ⟨D,hD,hcard⟩ := many_parameters m W p.totalDegree
  let st := fun o : Option ι => o.elim t s
  filter_upwards [back_many_scaled g hr hl ha (D*W) (fun o => momPref α u (st o)) p he]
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
  have hx := scale_S g' ha1 (b^J)
  have hk : (subK g' E).toSubring ≤ S g' E := R_le_S g'
  have hN := Nat.mul_pos (Nat.mul_pos hD hW) hq
  obtain ⟨κ,_,f,hsize,hm,hjet⟩ :=
    many_reduce hk hx hN (many_mem g' ha ha1 st J) p' hp'
      (back_scale g' ha hq hJ) ((m+1)*D)
  rw [hd,Fintype.card_option,Nat.add_sub_cancel] at hsize
  have hcount : W * Fintype.card κ < D * D ^ m :=
    lt_of_le_of_lt (Nat.mul_le_mul_left W hsize) hcard
  have hret := many_return g' ha ha1 hab hb hl st hm hjet
  have hcomp' := hcomp D (b^J) hD hq g' f hm hcount
  have hres := back_freeSet g hr hl J (fun i => momPref α u (s i)) hf
  have hfree := freeSet_transfer g' ha ha1 s J hres
  have hsol := many_field (M:=D*b^J) (D:=D) (Y:= Seam.mk V (momPref α u t)) (scale_ne ha (b^J))
    hx (scale_tiny g' ha ha1 hq) hk (many_mem g' ha ha1 s 0) hfree
  apply Exists.elim (hcomp' ?_)
  · exact fun c hc => hsol c hc.1 hc.2
  · intro j k
    obtain ⟨a,hle,hprod⟩ := option_product j k (manyZ V α u st 0)
    have hh := hret a hle
    rw [hprod] at hh
    exact hh
end
end SeamAI
