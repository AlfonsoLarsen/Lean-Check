module

public import Star.Neighbor
public import Star.Window
public import Star.GridUnit

/-! A pair straddling the right endpoint of the window contributes one
retained weight and one new weight, even when the signs are arbitrary. -/

@[expose] public section
open Filter Topology Seam Kepler.Moving
namespace Star
noncomputable section

/-- Multiplication adds the orders of two visible monomials. -/
lemma neighbor_initial_mul {K : Type} [Field K] {S : Subring K} {X x y : K} {i j : ℕ}
    (hx : Initial S X i x) (hy : Initial S X j y) (hX : X ∈ S) :
    Initial S X (i+j) (x*y) := by
  obtain ⟨a,ha,ha0,hai,v,hv,rfl⟩ := hx
  obtain ⟨c,hc,hc0,hci,t,ht,rfl⟩ := hy
  refine ⟨a*c, S.mul_mem ha hc, mul_ne_zero ha0 hc0, ?_, a*t+c*v+X*(v*t), ?_, ?_⟩
  · rw [mul_inv_rev]; exact S.mul_mem hci hai
  · exact S.add_mem (S.add_mem (S.mul_mem ha ht) (S.mul_mem hc hv))
      (S.mul_mem hX (S.mul_mem hv ht))
  · rw [pow_add]
    ring

variable {E : Subfield ℂ} [NumberField E] {U : Ultrafilter ℕ} {u : ℕ → ℕ}
  {α : E} {b L : ℕ}

lemma neighbor_row (g : Frame U u) (hα : α ≠ 0) (hα1 : ‖(α:ℂ)‖ < 1) (hb : 0 < b)
    (σ : ℕ → E) (hs : ∀ k, σ k = 1 ∨ σ k = -1) {j : ℕ} (hj : Row g α b L j) (n : ℕ) :
    Approx (R g E) (S g E) (scale U α u (b^(L+1))) b n
      (Seam.mk U (fun k => nsign α u σ (k+j))) := by
  let d := fun k => 1 - σ (k+j) * (α ^ u (k+j))^2
  have hd : Tendsto (fun k => ((d k)⁻¹ : E)) atTop (𝓝 1) := by
    have h := (nsign_limit hα hα1 g.mono σ hs).comp (tendsto_add_atTop_nat j)
    refine h.congr' (Eventually.of_forall fun k => ?_)
    dsimp only [Function.comp_apply, nsign, d]
    rw [div_right_comm, div_self (pow_ne_zero _ hα), one_div]
  have hd' : Tendsto (fun k => ((d k : E) : ℂ)⁻¹) atTop (𝓝 1) := by
    have hc := (continuous_subtypeVal (p := fun x : ℂ => x ∈ E)).continuousAt.tendsto.comp hd
    exact hc
  have hi : (Seam.mk U d)⁻¹ ∈ S g E :=
    (unit_lim g (v := fun k => (d k)⁻¹)
      (by simpa only [Subfield.coe_inv] using hd') one_ne_zero).1
  have hf : (Set.range fun k => σ (k+j)).Finite := by
    apply ((Set.finite_singleton (-1 : E)).insert 1).subset
    rintro x ⟨k,rfl⟩
    exact hs (k+j)
  have hm := R_le_S (E := E) g
  have hX := scale_S g hα1 (b^(L+1))
  have hx := hj n
  have hD : Approx (R g E) (S g E) (scale U α u (b^(L+1))) b n (Seam.mk U d) := by
    change Approx _ _ _ _ _ (1 - Seam.mk U (fun k => σ (k+j)) * atom U α u j ^ 2)
    exact Approx.one.sub ((Approx.const (finite_R g hf)).mul (hx.pow _ hm hX) hm hX)
  exact hx.div hD hm hX hb (fun _ => inv_R g) hi

/-- A prefix ending strictly before the first crossing pair stays on the grid. -/
lemma neighbor_prefix (g : Frame U u) (hα : α ≠ 0) (hα1 : ‖(α:ℂ)‖ < 1) (hb : 0 < b)
    (Y σ : ℕ → E) (hs : ∀ k, σ k = 1 ∨ σ k = -1)
    (hy : ∀ k, Y k = nsign α u σ k * nsign α u σ (k+1) + Y (k+1))
    (hrow : ∀ j ≤ L, Row g α b L j) (n : ℕ) :
    Approx (R g E) (S g E) (scale U α u (b^(L+1))) b n
      (Seam.mk U Y - Seam.mk U (fun k => Y (k+L))) := by
  let y := fun j => Seam.mk U (fun k => Y (k+j))
  let t := fun j => Seam.mk U (fun k => nsign α u σ (k+j))
  have diff (j : ℕ) : y j = t j * t (j+1) + y (j+1) := by
    unfold y t
    rw [← map_mul, ← map_add]
    apply congrArg (Seam.mk U)
    funext k
    simpa only [Pi.mul_apply, Pi.add_apply, Nat.add_assoc] using hy (k+j)
  suffices aux : ∀ j ≤ L, Approx (R g E) (S g E) (scale U α u (b^(L+1))) b n
      (Seam.mk U Y - y j) from aux L le_rfl
  intro j hj
  induction j with
  | zero =>
    have e : y 0 = Seam.mk U Y := rfl
    rw [e, sub_self]
    exact Approx.zero
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    have hx := neighbor_row g hα hα1 hb σ hs (hrow j hj') n
    have hz := neighbor_row g hα hα1 hb σ hs (hrow (j+1) hj) n
    have he : Seam.mk U Y - y (j+1) = Seam.mk U Y - y j + t j * t (j+1) := by
      rw [diff j]; ring
    rw [he]
    exact (ih hj').add (hx.mul hz (R_le_S g) (scale_S g hα1 _))

theorem neighbor_core : NeighborGoal := by
  intro E inst a b hab hb hc u hu hp hl α ha ha1 Y σ hs hrec hy htail
  apply geom_escape hab hb hc hu hp hl ha ha1 Y hy
  intro U g L hrow hfirst
  let d := a^L*b
  let X := scale U α u (b^(L+1))
  have hX : X ∈ S g E := scale_S g ha1 _
  have hL : Initial (S g E) X d (atom U α u L) := by
    simpa only [First, Nat.add_sub_cancel_left, pow_one] using hfirst L (by omega)
  have hpair := neighbor_initial_mul hL (first_next g (hfirst _ le_rfl)) hX
  let y := fun k => Y (k+L)
  let x := fun k => α ^ (u (k+L) + u (k+L+1))
  have hx : Initial (S g E) X (d+a^(L+1)) (Seam.mk U x) := by
    have he : Seam.mk U x = atom U α u L * atom U α u (L+1) := by
      unfold atom
      rw [← map_mul]
      apply congrArg (Seam.mk U)
      funext k
      simp only [x, Pi.mul_apply, pow_add, Nat.add_assoc]
    rwa [he]
  have hv : Tendsto (fun k => ((y k / x k : E) : ℂ)) atTop (𝓝 1) :=
    htail.comp (tendsto_add_atTop_nat L)
  have hi := initial_ratio g hv one_ne_zero (fun k => pow_ne_zero _ ha) hx
  have hpref := neighbor_prefix g ha ha1 (by omega : 0 < b) Y σ hs hrec hrow (d+a^(L+1)+1)
  refine ⟨d, dvd_mul_left _ _, hpref.finish ?_ hX⟩
  rw [sub_sub_cancel]
  exact hi

end
end Star
