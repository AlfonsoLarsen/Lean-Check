module

public import V2.Offsets
public import Mathlib.NumberTheory.Height.NumberField
public import Seam.Separation

/-! Two sizes for sequences in a single number field. -/
@[expose] public section

open Filter Topology Height
namespace Seam
noncomputable section

abbrev H (U : Ultrafilter ℕ) (E : Subfield ℂ) := Germ (U : Filter ℕ) E
variable {E : Subfield ℂ}

def mk (U : Ultrafilter ℕ) : (ℕ → E) →+* H U E where
  toFun x := (x : Germ (U : Filter ℕ) E)
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable {U : Ultrafilter ℕ} {u : ℕ → ℕ}

theorem mk_eq {x y : ℕ → E} : mk U x = mk U y ↔ x =ᶠ[(U : Filter ℕ)] y :=
  Germ.coe_eq

theorem rep (x : H U E) : ∃ f, mk U f = x :=
  Germ.inductionOn x (fun f => ⟨f,rfl⟩)

structure Frame (U : Ultrafilter ℕ) (u : ℕ → ℕ) : Prop where
  up : (U : Filter ℕ) ≤ atTop
  mono : StrictMono u
  pos : ∀ k, 0 < u k

variable (g : Frame U u)
include g in
lemma const_bound (c : ℝ) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ k in (U : Filter ℕ), c ≤ ε * (u k : ℝ) := by
  have ht : Tendsto (fun k => (u k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp g.mono.tendsto_atTop
  filter_upwards [(ht.eventually (eventually_ge_atTop (c/ε))).filter_mono g.up] with k hk
  exact (div_le_iff₀' h).mp hk

def slow (U : Ultrafilter ℕ) (u : ℕ → ℕ) (f : ℕ → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in (U : Filter ℕ), ‖(f k : ℂ)‖ ≤ Real.exp (ε * u k)

include g in
lemma slow_const {f : ℕ → E} (c : ℝ) (h : ∀ᶠ k in (U : Filter ℕ), ‖(f k : ℂ)‖ ≤ c) :
    slow U u f := by
  intro ε he
  filter_upwards [h, const_bound g c he] with k hk hk'
  exact (hk.trans hk').trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

def S (g : Frame U u) (E : Subfield ℂ) : Subring (H U E) where
  carrier := {x | ∃ f, mk U f = x ∧ slow U u f}
  zero_mem' := ⟨0, map_zero _, slow_const g 0 (Eventually.of_forall fun k => by simp)⟩
  one_mem' := ⟨1, map_one _, slow_const g 1 (Eventually.of_forall fun k => by simp)⟩
  neg_mem' := by
    rintro _ ⟨x, rfl,hx⟩
    refine ⟨-x, map_neg _ _, fun ε he => ?_⟩
    simpa using hx ε he
  mul_mem' := by
    rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    refine ⟨x*y, map_mul _ _ _, fun ε he => ?_⟩
    filter_upwards [hx _ (half_pos he), hy _ (half_pos he)] with k hk hk'
    simp only [Pi.mul_apply, Subfield.coe_mul, norm_mul]
    refine (mul_le_mul hk hk' (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]
  add_mem' := by
    rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    refine ⟨x+y, map_add _ _ _, fun ε he => ?_⟩
    filter_upwards [hx _ (half_pos he), hy _ (half_pos he),
      const_bound g (Real.log 2) (half_pos he)] with k hk hk' hb
    simp only [Pi.add_apply, Subfield.coe_add]
    refine (norm_add_le _ _).trans ((add_le_add hk hk').trans ?_)
    rw [← two_mul]
    have h := Real.exp_le_exp.mpr hb
    rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at h
    refine (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, ← add_mul, add_halves]

lemma mem_S {f : ℕ → E} : mk U f ∈ S g E ↔ slow U u f := by
  constructor
  · rintro ⟨x,hx,h⟩ ε he
    filter_upwards [mk_eq.mp hx, h ε he] with k hk h'
    rwa [← hk]
  · exact fun h => ⟨_, rfl, h⟩

variable [NumberField E]

def small (U : Ultrafilter ℕ) (u : ℕ → ℕ) (f : ℕ → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in (U : Filter ℕ), logHeight₁ (f k) ≤ ε * u k

def R (g : Frame U u) (E : Subfield ℂ) [NumberField E] : Subring (H U E) where
  carrier := {x | ∃ f, mk U f = x ∧ small U u f}
  zero_mem' := ⟨0, map_zero _, fun ε he => by simpa using const_bound g 0 he⟩
  one_mem' := ⟨1, map_one _, fun ε he => by simpa using const_bound g 0 he⟩
  neg_mem' := by
    rintro _ ⟨x,rfl,hx⟩
    refine ⟨-x, map_neg _ _, fun ε he => ?_⟩
    simpa [logHeight₁_neg] using hx ε he
  mul_mem' := by
    rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    refine ⟨x*y, map_mul _ _ _, fun ε he => ?_⟩
    filter_upwards [hx _ (half_pos he), hy _ (half_pos he)] with k hk hk'
    exact (logHeight₁_mul_le _ _).trans ((add_le_add hk hk').trans_eq (by ring))
  add_mem' := by
    rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    refine ⟨x+y, map_add _ _ _, fun ε he => ?_⟩
    have hp : 0 < ε/3 := by positivity
    filter_upwards [hx _ hp, hy _ hp, const_bound g (totalWeight E * Real.log 2) hp] with k hk hk' hb
    exact (logHeight₁_add_le _ _).trans ((add_le_add (add_le_add hb hk) hk').trans_eq (by ring))

lemma mem_R {f : ℕ → E} : mk U f ∈ R g E ↔ small U u f := by
  constructor
  · rintro ⟨x,hx,h⟩ ε he
    filter_upwards [mk_eq.mp hx, h ε he] with k hk h'
    rwa [← hk]
  · exact fun h => ⟨_, rfl, h⟩

lemma inv_R {x : H U E} (hx : x ∈ R g E) : x⁻¹ ∈ R g E := by
  obtain ⟨f,rfl,hf⟩ := hx
  refine ⟨f⁻¹, rfl, fun ε he => ?_⟩
  simpa [logHeight₁_inv] using hf ε he

lemma finite_R {f : ℕ → E} (h : (Set.range f).Finite) : mk U f ∈ R g E := by
  obtain ⟨C,hC⟩ := (h.image logHeight₁).bddAbove
  apply (mem_R g).mpr
  intro ε he
  filter_upwards [const_bound g C he] with k hk
  exact (hC (Set.mem_image_of_mem _ (Set.mem_range_self k))).trans hk

end
end Seam
