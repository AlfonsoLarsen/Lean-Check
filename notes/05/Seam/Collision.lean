module

public import Seam.CollisionBase
public import Seam.Returns

/-! Collision classes in the Taylor rectangle. -/

@[expose] public section

open Filter Topology
namespace Seam

/-- Removing the initial index makes all exponents in the class proportional
to the inverse powers of the limiting ratio. -/
private theorem shift_weight {a b J w t i r s : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hij : t+i ≤ J) (ht : r * (a^t * b^(J-t)) = w)
    (hi : s * (a^(t+i) * b^(J-(t+i))) = w) : s * a^i = r * b^i := by
  apply Nat.mul_right_cancel (show 0 < a^t * b^(J-(t+i)) from
    Nat.mul_pos (pow_pos ha _) (pow_pos hb _))
  calc
    s * a^i * (a^t * b^(J-(t+i))) = s * (a^(t+i) * b^(J-(t+i))) := by
      rw [pow_add]; ring
    _ = r * (a^t * b^(J-t)) := hi.trans ht.symm
    _ = r * b^i * (a^t * b^(J-(t+i))) := by
      conv => lhs; rw [show J-t = i + (J-(t+i)) by omega, pow_add]
      ring

/-- A nonempty class of nonzero coefficients cannot cancel eventually. -/
theorem frequent_class {E : Subfield ℂ} {a b : ℕ} (hab : b < a) (hb : 2 ≤ b)
    (hc : a.Coprime b) {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    {α : E} (ha0 : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (c : ℕ → E)
    (I : Finset (ℕ × ℕ)) (hi : I.Nonempty) (J w : ℕ) (hw : 0 < w)
    (hI : ∀ p ∈ I, p.1 ≤ J ∧ p.2 * (a^p.1 * b^(J-p.1)) = w ∧ c p.2 ≠ 0) :
    ∃ᶠ k in atTop, ∑ p ∈ I, c p.2 * α ^ (p.2 * u (k+p.1)) ≠ 0 := by
  obtain ⟨p₀,h₀,hmin⟩ := I.exists_min_image Prod.fst hi
  let t := p₀.1
  have ha : 0 < a := by omega
  have hb' : 0 < b := by omega
  let shift : ℕ × ℕ → ℕ := fun p => p.1 - t
  let A := I.image shift
  let m : ℕ → ℕ := fun i => w / (a^(t+i) * b^(J-(t+i)))
  let C : ℕ → ℂ := fun i => E.subtype (c (m i))
  have h0 : 0 ∈ A := Finset.mem_image.mpr ⟨p₀,h₀,Nat.sub_self t⟩
  have hfst (p) (h : p ∈ I) : t + shift p = p.1 := Nat.add_sub_of_le (hmin p h)
  have hsnd (p) (h : p ∈ I) : m (shift p) = p.2 := by
    unfold m
    rw [hfst p h]
    exact Nat.div_eq_of_eq_mul_left (Nat.mul_pos (pow_pos ha _) (pow_pos hb' _))
      (hI p h).2.1.symm
  have hm (i) (hi' : i ∈ A) : t+i ≤ J ∧
      m i * (a^(t+i) * b^(J-(t+i))) = w ∧ c (m i) ≠ 0 := by
    obtain ⟨p,h,rfl⟩ := Finset.mem_image.mp hi'
    rw [hfst p h, hsnd p h]
    exact hI p h
  have hm0 : m 0 * (a^t * b^(J-t)) = w := (hm 0 h0).2.1
  have hmpos (i) (h : i ∈ A) : 0 < m i := by
    apply Nat.pos_of_ne_zero
    intro hz
    have he := (hm i h).2.1
    rw [hz, zero_mul] at he
    exact hw.ne' he.symm
  have hC (i) (h : i ∈ A) : C i ≠ 0 := by
    intro hz
    exact (hm i h).2.2 (Subtype.ext hz)
  have hwt (i) (h : i ∈ A) : m i * a^i = m 0 * b^i :=
    shift_weight ha hb' (hm i h).1 hm0 (hm i h).2.1
  have hinj : Set.InjOn shift ↑I := by
    intro p hp' q hq' he
    exact Prod.ext ((hfst p hp').symm.trans ((congrArg (t + ·) he).trans (hfst q hq')))
      ((hsnd p hp').symm.trans ((congrArg m he).trans (hsnd q hq')))
  by_contra hn
  obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp hn)
  have hα : (α:ℂ) ≠ 0 := fun hz => ha0 (Subtype.ext hz)
  apply no_relation hab hb hc hu hp hlim hα ha1 A m C h0 hmpos hC hwt
  refine eventually_atTop.mpr ⟨N+t, ?_⟩
  intro k hk
  have hs := not_not.mp (hN (k-t) (by omega))
  have hs' := congrArg E.subtype hs
  rw [map_sum, map_zero] at hs'
  rw [Finset.sum_image hinj]
  refine Eq.trans (Finset.sum_congr rfl ?_) hs'
  intro p h
  have hidx : k + shift p = k-t+p.1 := by
    have hf := hfst p h
    omega
  unfold C
  rw [hidx, hsnd p h, map_mul, map_pow]
  rfl

end Seam
