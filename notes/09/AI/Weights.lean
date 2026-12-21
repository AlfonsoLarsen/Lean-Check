module
public import AI.WeightsTail
public import Star.Affine

/-! A polynomial weight is not a finite mask. The varying factors live in the
coefficient field of the window, because their logarithmic heights are sublinear. -/

@[expose] public section
open Height Filter Topology Seam Polynomial Kepler.Moving Star
namespace SeamAI
noncomputable section

variable {E : Subfield ℂ} [NumberField E] {u : ℕ → ℕ} {α : E} {w : ℕ → E}

theorem Light.shifted (hw : Light u w)
    {r : ℝ} (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 r))
    {U : Ultrafilter ℕ} (g : Frame U u) (j : ℕ) :
    Seam.mk U (fun k => w (k+j)) ∈ R g E := by
  have h : Tendsto (fun k => logHeight₁ (w (k+j)) / (u k:ℝ)) atTop (𝓝 0) := by
    have hh := (hw.comp (tendsto_add_atTop_nat j)).mul (ratio_steps g.pos hl j)
    rw [zero_mul] at hh
    refine hh.congr (fun k => ?_)
    simp only [Function.comp_apply, div_mul_div_cancel₀ (show (u (k+j):ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (g.pos (k+j)).ne')]
  apply (mem_R _).mpr
  intro ε he
  filter_upwards [(h.eventually (ge_mem_nhds he)).filter_mono g.up] with k hk
  exact (div_le_iff₀ (Nat.cast_pos.mpr (g.pos k))).mp hk

theorem Light.impossible (hw : Light u w) (hne : ∀ᶠ k in atTop, w k ≠ 0)
    {a b : ℕ} (hab : b < a) (hb : 2 ≤ b) (hc : a.Coprime b)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    (s : E) (hs : (s:ℂ) = ∑' k, ((row α u w k : E):ℂ)) : False := by
  have hr : 1 < (a:ℝ)/b := by
    rw [one_lt_div (Nat.cast_pos.mpr (show 0 < b by omega))]
    exact_mod_cast hab
  let Y := part s (row α u w)
  have hlim := hw.tail hne hu hp ha ha1 hr hl s hs
  apply geom_escape hab hb hc hu hp hl ha ha1 Y (hw.budget hu hp hr hl s)
  intro U g L hrow hfst
  refine ⟨0, dvd_zero _, ?_⟩
  rw [zero_add]
  let T := scale U α u (b^(L+1))
  let W := a^(L+1)
  let V := fun i => Seam.mk U (fun k => Y (k+i))
  have hT : T ∈ S g E := scale_S g ha1 _
  have aux (i : ℕ) (h : i ≤ L+1) : Star.Open (R g E) (S g E) T b W (V i) := by
    induction h using Nat.decreasingInduction with
    | self =>
      refine ⟨0, Approx.zero, ?_⟩
      rw [sub_zero]
      let j := L+1
      let f : ℕ → E := fun k => w (k+j)
      let x : ℕ → E := fun k => α ^ u (k+j)
      let y : ℕ → E := fun k => Y (k+j)
      have hev : ∀ᶠ k in (U : Filter ℕ), f k ≠ 0 :=
        ((tendsto_add_atTop_nat j).eventually hne).filter_mono g.up
      have hw0 : Seam.mk U f ≠ 0 := by
        intro hz
        obtain ⟨k,hk,hz'⟩ := (hev.and
          (mk_eq.mp (show Seam.mk U f = Seam.mk U (fun _ => (0:E)) from hz))).exists
        exact hk hz'
      have hwr := hw.shifted hl g j
      have hi := initial_mul (first_next g (hfst (L+1) le_rfl)) (R_le_S g hwr)
        (R_le_S g (inv_R g hwr)) hw0
      have ht : Tendsto (fun k => ((y k / (f k * x k) : E) : ℂ)) atTop (𝓝 1) :=
        hlim.comp (tendsto_add_atTop_nat j)
      obtain ⟨hm,hin,hn⟩ := unit_lim g ht one_ne_zero
      have eq : V (L+1) = Seam.mk U (fun k => y k / (f k * x k)) *
          (Seam.mk U f * atom U α u j) := by
        unfold atom V
        rw [← map_mul, ← map_mul]
        apply mk_eq.mpr
        filter_upwards [hev] with k hk
        exact (div_mul_cancel₀ _ (mul_ne_zero hk (pow_ne_zero _ ha))).symm
      rw [eq]
      exact initial_mul hi hm hin hn
    | of_succ i h ih =>
      have hi : i ≤ L := by omega
      have hpq := (rat_grid hb hu ha1 X (1-X) (by simp) g L i hi (hrow i hi) (W+1)).1
      simp only [eval_X,eval_sub,eval_one] at hpq
      have hz := (Approx.const (hw.shifted hl g i)).mul hpq (R_le_S g) hT
      have hstep : V i = Seam.mk U (fun k => w (k+i)) *
          Seam.mk U (fun k => α ^ u (k+i) / (1 - α ^ u (k+i))) + V (i+1) := by
        unfold V
        rw [← map_mul, ← map_add]
        apply congrArg (Seam.mk U)
        funext k
        simp only [Y,part, Pi.add_apply, Pi.mul_apply, ← Nat.add_assoc, Finset.sum_range_succ]
        unfold row
        ring
      rw [hstep]
      exact Star.Open.add_left hz ih
  exact (aux 0 (Nat.zero_le _)).finish hT

/-- One fixed number field for the base and the coefficients, with no boundedness
assumption on their values or on the number of distinct coefficients. -/
theorem light_lambert (hw : Light u w) (hne : ∀ᶠ k in atTop, w k ≠ 0)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 (r:ℝ))) :
    (∑' k, ((row α u w k : E):ℂ)) ∉ E := by
  intro hs
  obtain ⟨a,b,hab,hb,hc,heq⟩ := fixed_ratio_parts r hr hn
  rw [← heq] at hl
  exact hw.impossible hne hab hb hc hu hp ha ha1 hl ⟨_,hs⟩ rfl

def polynomialRow (q : ℂ) (u : ℕ → ℕ) (p : Polynomial ℂ) (k : ℕ) :=
  p.eval (u k : ℂ) * (q ^ u k / (1 - q ^ u k))

omit [NumberField E] in
theorem poly_map (p : Polynomial E) (α : E) (u : ℕ → ℕ) :
    (fun k => ((row α u (fun i => p.eval (u i : E)) k : E) : ℂ)) =
      polynomialRow (α:ℂ) u (p.map E.subtype) := by
  funext k
  change E.subtype (row α u (fun i => p.eval (u i : E)) k) = _
  simp only [polynomialRow,row,map_mul,map_div₀,map_pow,map_sub,map_one,
    ← eval_map_apply,map_natCast]
  rfl

theorem polynomial_summable (q : ℂ) (hq : IsAlgebraic ℚ q) (h0 : q ≠ 0) (h1 : ‖q‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k) (p : Polynomial ℂ)
    (halg : ∀ i, IsAlgebraic ℚ (p.coeff i)) :
    Summable (polynomialRow q u p) := by
  obtain ⟨K, _, hqK, _, ⟨p',h⟩, _⟩ := SeamStar.mask_field (fun _ : Unit => p)
      (fun _ => p) (fun _ => halg) (fun _ => halg) q 0 hq isAlgebraic_zero
  let x : K := ⟨q,hqK⟩
  have hx : x ≠ 0 := fun e => h0 (congrArg K.subtype e)
  have hs := (light_poly (p' ()) hu).summable hu hp hx h1
  rwa [poly_map,h] at hs

/-- Every nontrivial finite polynomial combination of the Lambert weights
has transcendental sum. Includes independence from the constant 1. -/
theorem polynomial_transcendental (q : ℂ) (hq : IsAlgebraic ℚ q) (h0 : q ≠ 0) (h1 : ‖q‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k) (p : Polynomial ℂ)
    (halg : ∀ i, IsAlgebraic ℚ (p.coeff i)) (hp0 : p ≠ 0)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 (r:ℝ))) :
    Transcendental ℚ (∑' k, polynomialRow q u p k) := by
  intro hs
  let s := ∑' k, polynomialRow q u p k
  obtain ⟨K, _, hqK, hsK, ⟨p',h⟩, _⟩ := SeamStar.mask_field (fun _ : Unit => p)
      (fun _ => p) (fun _ => halg) (fun _ => halg) q s hq hs
  let x : K := ⟨q,hqK⟩
  have hx : x ≠ 0 := fun e => h0 (congrArg K.subtype e)
  have hne : p' () ≠ 0 := by
    intro he
    apply hp0
    have hh : (p' ()).map K.subtype = p := h ()
    rw [← hh, he, Polynomial.map_zero]
  have hK := light_lambert (light_poly (p' ()) hu) (eval_ne_eventually hne hu)
    hu hp hx h1 r hr hn hl
  rw [poly_map,h] at hK
  exact hK hsK

end
end SeamAI
