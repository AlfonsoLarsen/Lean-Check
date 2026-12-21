module
public import Star.Window
public import Star.GridUnit
public import Star.ProductGoal

/-! Backward propagation through an affine recursion. -/

@[expose] public section
open Seam Filter Topology Kepler.Moving Height
namespace Star
noncomputable section
variable {E : Subfield ℂ} [NumberField E] {u : ℕ → ℕ}
  {α : E} {a b : ℕ} {c : ℂ}

theorem affine_escape (hab : b < a) (hb : 2 ≤ b) (hc : a.Coprime b)
    (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (Y z G : ℕ → E)
    (hrec : ∀ k, Y k = z k + G k * Y (k+1))
    (hy : ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (Y k) ≤ C * (u k : ℝ))
    (hlim : Tendsto (fun k => ((Y k / α^(u k) : E) : ℂ)) atTop (𝓝 c))
    (h0 : c ≠ 0)
    (hG : Tendsto (fun k => (G k:ℂ)) atTop (𝓝 1))
    (hgrid : ∀ {U : Ultrafilter ℕ} (g : Frame U u) (L j : ℕ), j ≤ L →
      Row g α b L j → ∀ n, Approx (R g E) (S g E) (scale U α u (b^(L+1))) b n
        (Seam.mk U (fun k => z (k+j))) ∧
      Approx (R g E) (S g E) (scale U α u (b^(L+1))) b n
        (Seam.mk U (fun k => G (k+j)))) : False := by
  apply geom_escape hab hb hc hu hp hl ha ha1 Y hy
  intro U g L hw hi
  refine ⟨0, dvd_zero _, ?_⟩
  rw [zero_add]
  let T := scale U α u (b^(L+1))
  let W := a^(L+1)
  let V := fun i => Seam.mk U (fun k => Y (k+i))
  have hT : T ∈ S g E := scale_S g ha1 _
  have aux (i : ℕ) (h : i ≤ L+1) : Open (R g E) (S g E) T b W (V i) := by
    induction h using Nat.decreasingInduction with
    | self =>
      refine ⟨0, Approx.zero, ?_⟩
      rw [sub_zero]
      exact initial_ratio g (y := fun k => Y (k+(L+1)))
        (x := fun k => α ^ u (k+(L+1)))
        (hlim.comp (tendsto_add_atTop_nat _)) h0
        (fun k => pow_ne_zero _ ha) (first_next g (hi (L+1) le_rfl))
    | of_succ i h ih =>
      have hstep : V i = Seam.mk U (fun k => z (k+i)) +
          Seam.mk U (fun k => G (k+i)) * V (i+1) := by
        unfold V
        rw [← map_mul, ← map_add]
        apply congrArg (Seam.mk U)
        funext k
        simpa only [Pi.add_apply, Pi.mul_apply, add_assoc] using hrec (k+i)
      have hi' : i ≤ L := by omega
      obtain ⟨hz,hg⟩ := hgrid g L i hi' (hw i hi') (W+1)
      obtain ⟨_,hin,hne⟩ := unit_lim g (v := fun k => G (k+i))
        (hG.comp (tendsto_add_atTop_nat _)) one_ne_zero
      rw [hstep]
      exact Open.add_left hz (Open.mul_left hg ih (R_le_S g) hT hin hne)
  exact (aux 0 (Nat.zero_le _)).finish hT

theorem product_core : ProductGoal := by
  intro E inst a b hab hb hc u hu hp hl α ha ha1 Y hrec hy hlim
  refine affine_escape hab hb hc hu hp hl ha ha1 Y (fun k => α ^ u k)
    (fun k => 1 + α ^ u k) hrec hy hlim one_ne_zero ?_ ?_
  · simpa only [Subfield.coe_add,Subfield.coe_one,add_zero,Nat.add_zero] using
      (atom_lim α ha1 hu 0).const_add (1:ℂ)
  · intro U g L j _ hx n
    refine ⟨hx n, ?_⟩
    exact Approx.one.add (hx n)

variable {U : Ultrafilter ℕ}

theorem poly_row (P : Polynomial E) (g : Frame U u) (L j : ℕ)
    (hrow : Row g α b L j) (n : ℕ) (ha1 : ‖(α : ℂ)‖ < 1) :
    Approx (R g E) (S g E) (scale U α u (b^(L+1))) b n
      (Seam.mk U (fun k => P.eval (α^u (k+j)))) := by
  induction P using Polynomial.induction_on' with
  | add P Q ih iq =>
    simp only [Polynomial.eval_add]
    exact ih.add iq
  | monomial i c =>
    have h : Seam.mk U (fun _ => c) ∈ R g E := finite_R g (by simp)
    simp only [Polynomial.eval_monomial]
    exact
      (Approx.const h).mul ((hrow n).pow i (R_le_S g) (scale_S g ha1 _))
        (R_le_S g) (scale_S g ha1 _)

theorem rat_grid (hb : 2 ≤ b) (hu : StrictMono u) (ha1 : ‖(α : ℂ)‖ < 1)
    (P Q : Polynomial E) (hQ0 : Q.eval 0 = 1) (g : Frame U u)
    (L j : ℕ) (_hj : j ≤ L) (hrow : Row g α b L j) (n : ℕ) :
    Approx (R g E) (S g E) (scale U α u (b^(L+1))) b n
      (Seam.mk U (fun k => P.eval (α^u (k+j)) / Q.eval (α^u (k+j)))) ∧
    Approx (R g E) (S g E) (scale U α u (b^(L+1))) b n
      (Seam.mk U (fun k => 1 + P.eval (α^u (k+j)) / Q.eval (α^u (k+j)))) := by
  have hq : Tendsto (fun k => ((Q.eval (α^u (k+j)) : E) : ℂ)) atTop (𝓝 1) := by
    have h := (Q.map E.subtype).continuous.tendsto (0:ℂ) |>.comp (atom_lim α ha1 hu j)
    have hz : (Q.map E.subtype).eval 0 = 1 := by rw [Polynomial.eval_zero_map,hQ0,map_one]
    rw [hz] at h
    exact h.congr' (Eventually.of_forall fun k => (Polynomial.eval_map_apply E.subtype (α^u (k+j))))
  obtain ⟨_,hi,_⟩ := unit_lim g hq one_ne_zero
  have h := (poly_row P g L j hrow n ha1).div (poly_row Q g L j hrow n ha1)
    (R_le_S g) (scale_S g ha1 _) (by omega) (fun _ => inv_R g) hi
  exact ⟨h,Approx.one.add h⟩

end
end Star
