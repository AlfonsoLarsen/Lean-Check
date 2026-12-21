module
public import Star.Grid

/-! Unit denominators and transport of an exposed term through a homography.
In the applications R is the ring of germs of small logarithmic height.
It is closed under inverses. S bounds the growth at the chosen embedding. -/

@[expose] public section
open Kepler.Moving
namespace Star
variable {K : Type} [Field K] {R S : Subring K} {U x y : K} {b n w : ℕ}

namespace Approx

open Polynomial

/-- The constant term modulo US is represented in R. -/
lemma residue (hx : Approx R S U b n x) (hrs : R ≤ S) (hu : U ∈ S)
    (hb : 0 < b) (hn : 0 < n) : ∃ a ∈ R, Scaled S U 1 (x-a) := by
  obtain ⟨f, hf, h⟩ := hx
  have hdiv : X ∣ f - C (f.coeff 0) := X_dvd_iff.mpr (by simp)
  obtain ⟨p, hp⟩ := hdiv
  have hpr (i : ℕ) : p.coeff i ∈ S := by
    rw [← coeff_X_mul, ← hp, coeff_sub, coeff_C, ite_eq_right (Nat.succ_ne_zero _), sub_zero]
    exact hrs (hf (i+1))
  have h' : Scaled S U b (f.eval (U^b) - f.coeff 0) := by
    refine ⟨p.eval (U^b), eval_mem_subring p hpr (S.pow_mem hu _), ?_⟩
    simpa only [eval_sub, eval_C, eval_mul, eval_X] using
      congrArg (fun q : Polynomial K => q.eval (U^b)) hp
  obtain ⟨v,hv,he⟩ := h.weaken hu hn
  obtain ⟨t,ht,he'⟩ := h'.weaken hu hb
  refine ⟨_, hf 0, v+t, S.add_mem hv ht, ?_⟩
  rw [mul_add, ← he, ← he', sub_add_sub_cancel]

/-- Any reciprocal that stays in S stays approximable on the same grid.
No extension of the coefficient ring is needed. -/
lemma inv (hx : Approx R S U b n x) (hrs : R ≤ S) (hu : U ∈ S) (hb : 0 < b)
    (hr : ∀ a : K, a ∈ R → a⁻¹ ∈ R) (hi : x⁻¹ ∈ S) :
    Approx R S U b n x⁻¹ := by
  by_cases hx0 : x = 0
  · rw [hx0, inv_zero]
    exact zero
  by_cases hn : n = 0
  · subst n
    exact zero.shift ⟨_, hi, by simp⟩
  obtain ⟨a, ha, v, hv, he⟩ := hx.residue hrs hu hb (Nat.pos_of_ne_zero hn)
  rw [pow_one] at he
  by_cases h0 : a = 0
  · rw [h0, sub_zero] at he
    have e : U * (v*x⁻¹) = 1 := by rw [← mul_assoc, ← he, mul_inv_cancel₀ hx0]
    refine zero.shift ⟨(v*x⁻¹)^n*x⁻¹, S.mul_mem (S.pow_mem (S.mul_mem hv hi) _) hi, ?_⟩
    rw [← mul_assoc, ← mul_pow, e, one_pow, one_mul, sub_zero]
  have hai := hr a ha
  have happ := (hx.sub (const ha)).mul (const hai) hrs hu
  have hs : Scaled S U 1 ((x-a)*a⁻¹) :=
    ⟨v*a⁻¹, S.mul_mem hv (hrs hai), by rw [he, pow_one, mul_assoc]⟩
  have eq : (1+(x-a)*a⁻¹)⁻¹ = a*x⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ h0, add_sub_cancel, mul_inv_rev, inv_inv]
  have hmem : (1+(x-a)*a⁻¹)⁻¹ ∈ S := eq.symm ▸ S.mul_mem (hrs ha) hi
  have h := (const hai).mul (happ.inv_one_add hrs hu hs hmem) hrs hu
  rwa [eq, inv_mul_cancel_left₀ h0] at h

lemma div (hx : Approx R S U b n x) (hy : Approx R S U b n y)
    (hrs : R ≤ S) (hu : U ∈ S) (hb : 0 < b)
    (hr : ∀ a : K, a ∈ R → a⁻¹ ∈ R) (hi : y⁻¹ ∈ S) :
    Approx R S U b n (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul (hy.inv hrs hu hb hr hi) hrs hu

end Approx

/-- Transport of a visible discrepancy through a homography. The determinant
condition prevents the numerator and denominator from erasing the discrepancy. -/
lemma initial_mobius {a c d e : K} (hx : Initial S U w (y-x))
    (hdet : a*e-c*d ∈ S) (hdi : (a*e-c*d)⁻¹ ∈ S) (hd0 : a*e-c*d ≠ 0)
    (ht : d*x+e ∈ S) (hti : (d*x+e)⁻¹ ∈ S) (ht0 : d*x+e ≠ 0)
    (hs : d*y+e ∈ S) (hsi : (d*y+e)⁻¹ ∈ S) (hs0 : d*y+e ≠ 0) :
    Initial S U w ((a*y+c)/(d*y+e) - (a*x+c)/(d*x+e)) := by
  have f : (a*y+c)/(d*y+e) - (a*x+c)/(d*x+e) =
      ((a*e-c*d) * ((d*y+e)⁻¹ * (d*x+e)⁻¹)) * (y-x) := by
    rw [div_sub_div _ _ hs0 ht0, ← mul_inv, div_eq_mul_inv]
    ring
  rw [f]
  refine initial_mul hx (S.mul_mem hdet (S.mul_mem hsi hti)) ?_
    (mul_ne_zero hd0 (mul_ne_zero (inv_ne_zero hs0) (inv_ne_zero ht0)))
  rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv]
  exact S.mul_mem (S.mul_mem ht hs) hdi

lemma Approx.mobius {a c d e : K} (hx : Approx R S U b n x)
    (ha : Approx R S U b n a) (hc : Approx R S U b n c)
    (hd : Approx R S U b n d) (he : Approx R S U b n e)
    (hrs : R ≤ S) (hu : U ∈ S) (hb : 0 < b)
    (hr : ∀ a : K, a ∈ R → a⁻¹ ∈ R) (hi : (d*x+e)⁻¹ ∈ S) :
    Approx R S U b n ((a*x+c)/(d*x+e)) :=
  ((ha.mul hx hrs hu).add hc).div ((hd.mul hx hrs hu).add he) hrs hu hb hr hi

end Star

namespace Star
variable {K : Type} [Field K]

/-- A discrepancy of exact weight w outside the approximated grid.
The grid and gap arithmetic are imposed by the application. -/
def Open (R S : Subring K) (U : K) (b w : ℕ) (y : K) : Prop :=
  ∃ x, Approx R S U b (w+1) x ∧ Initial S U w (y-x)

/-- Principal units in the chosen local ring. -/
def Stable (S : Subring K) (U : K) : Prop :=
  ∀ v ∈ S, 1 + U * v ≠ 0 ∧ (1 + U * v)⁻¹ ∈ S

variable {R S : Subring K} {U x y : K} {b w : ℕ}

/-- A change by order one or higher preserves the unit property. -/
lemma Stable.unit (hst : Stable S U) (hxy : Scaled S U 1 (x-y))
    (hy : y⁻¹ ∈ S) (hy0 : y ≠ 0) : x ≠ 0 ∧ x⁻¹ ∈ S := by
  obtain ⟨v,hv,h⟩ := hxy
  rw [pow_one] at h
  obtain ⟨hm,hi⟩ := hst (v*y⁻¹) (S.mul_mem hv hy)
  have he : x = (1+U*(v*y⁻¹))*y := by
    rw [add_mul, one_mul, mul_assoc U, mul_assoc v, inv_mul_cancel₀ hy0, mul_one, ← h]
    ring
  rw [he, mul_inv_rev]
  exact ⟨mul_ne_zero hm hy0, S.mul_mem hy hi⟩

namespace Open

lemma add_left (hx : Approx R S U b (w+1) x) (hy : Open R S U b w y) :
    Open R S U b w (x+y) := by
  obtain ⟨v,hv,h⟩ := hy
  refine ⟨_, hx.add hv, ?_⟩
  rwa [add_sub_add_left_eq_sub]

lemma mul_left (hx : Approx R S U b (w+1) x) (hy : Open R S U b w y)
    (hrs : R ≤ S) (hu : U ∈ S) (hxi : x⁻¹ ∈ S) (hx0 : x ≠ 0) :
    Open R S U b w (x*y) := by
  obtain ⟨v,hv,h⟩ := hy
  refine ⟨_, hx.mul hv hrs hu, ?_⟩
  rw [← mul_sub]
  exact initial_mul h (hx.mem hrs hu) hxi hx0

lemma finish (hy : Open R S U b w y) (hu : U ∈ S) :
    ∃ f : Polynomial K, (∀ i, f.coeff i ∈ R) ∧ Initial S U w (y-f.eval (U^b)) := by
  obtain ⟨v,hv,h⟩ := hy
  exact hv.finish h hu

lemma mem (hy : Open R S U b w y) (hrs : R ≤ S) (hu : U ∈ S) : y ∈ S := by
  obtain ⟨v,hv,h⟩ := hy
  obtain ⟨t,ht,he⟩ := h.scaled hu
  rw [sub_eq_iff_eq_add.mp he]
  exact S.add_mem (S.mul_mem (S.pow_mem hu _) ht) (hv.mem hrs hu)

/-- A homography preserves the exposed discrepancy when its determinant
and the denominator at the actual input are units. -/
lemma mobius {a c d e : K} (hy : Open R S U b w y)
    (ha : Approx R S U b (w+1) a) (hc : Approx R S U b (w+1) c)
    (hd : Approx R S U b (w+1) d) (he : Approx R S U b (w+1) e)
    (hrs : R ≤ S) (hu : U ∈ S) (hb : 0 < b) (hw : 0 < w)
    (hr : ∀ a : K, a ∈ R → a⁻¹ ∈ R) (hst : Stable S U)
    (hdi : (a*e-c*d)⁻¹ ∈ S) (hd0 : a*e-c*d ≠ 0)
    (hsi : (d*y+e)⁻¹ ∈ S) (hs0 : d*y+e ≠ 0) :
    Open R S U b w ((a*y+c)/(d*y+e)) := by
  have hs := S.add_mem (S.mul_mem (hd.mem hrs hu) (hy.mem hrs hu)) (he.mem hrs hu)
  obtain ⟨x, hx, h⟩ := hy
  have ht := S.add_mem (S.mul_mem (hd.mem hrs hu) (hx.mem hrs hu)) (he.mem hrs hu)
  have hdet := ((ha.mul he hrs hu).sub (hc.mul hd hrs hu)).mem hrs hu
  obtain ⟨v,hv,hv'⟩ := (h.scaled hu).weaken hu hw
  have hdif : Scaled S U 1 ((d*x+e)-(d*y+e)) := by
    refine ⟨-(d*v), S.neg_mem (S.mul_mem (hd.mem hrs hu) hv), ?_⟩
    rw [mul_neg, mul_left_comm (U^1) d v, ← hv']
    ring
  obtain ⟨ht0,hti⟩ := hst.unit hdif hsi hs0
  exact ⟨_, hx.mobius ha hc hd he hrs hu hb hr hti,
    initial_mobius h hdet hdi hd0 ht hti ht0 hs hsi hs0⟩

end Open
end Star
