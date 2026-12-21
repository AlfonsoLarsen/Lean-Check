module

public import Star.Affine

/-! The selected masks are arbitrary. A nonzero leading coefficient
need only occur infinitely often. Freeze a mask at the first omitted
row and propagate backwards through the retained affine maps. -/

@[expose] public section
open Seam Filter Topology Kepler.Moving Height
namespace Star
noncomputable section

variable {E : Subfield ℂ} [NumberField E] {u : ℕ → ℕ}
  {α : E} {a b : ℕ}

omit [NumberField E] in
lemma moving_lead {U : Ultrafilter ℕ} (g : Frame U u)
    (ha : α ≠ 0) (Y t : ℕ → E) (ht : (Set.range t).Finite)
    (hlim : Tendsto (fun k => ((Y k / α ^ u k - t k : E) : ℂ)) atTop (𝓝 0))
    (j : ℕ) (hn : Seam.mk U (fun k => t (k+j)) ≠ 0)
    {X : H U E} {w : ℕ} (hi : Initial (S g E) X w (atom U α u j)) :
    Initial (S g E) X w (Seam.mk U (fun k => Y (k+j))) := by
  obtain ⟨v,_,hv⟩ := (Ultrafilter.eventually_exists_mem_iff (f := U)
    (P := fun v k => t (k+j) = v) ht).mp
      (Eventually.of_forall fun k => ⟨_,Set.mem_range_self _,rfl⟩)
  have hv0 : (v : ℂ) ≠ 0 := by
    intro h
    have e : v = 0 := Subtype.ext h
    exact hn ((mk_eq (y := fun _ => (0:E))).mpr (hv.mono fun k hk => hk.trans e))
  let c := fun k => Y (k+j) / α ^ u (k+j) - t (k+j) + v
  have hc : Tendsto (fun k => (c k : ℂ)) atTop (𝓝 (v : ℂ)) := by
    simpa only [Function.comp_apply, c, Subfield.coe_add, zero_add] using
      (hlim.comp (tendsto_add_atTop_nat j)).add_const (v : ℂ)
  obtain ⟨hm,hin,hne⟩ := unit_lim g hc hv0
  have he : Seam.mk U c * atom U α u j = Seam.mk U (fun k => Y (k+j)) := by
    unfold atom
    rw [← map_mul]
    apply mk_eq.mpr
    filter_upwards [hv] with k hk
    simp only [Pi.mul_apply,c,hk,sub_add_cancel,div_mul_cancel₀ _ (pow_ne_zero _ ha)]
  rw [← he]
  exact initial_mul hi hm hin hne

theorem affine_frequent (hab : b < a) (hb : 2 ≤ b) (hc : a.Coprime b)
    (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (Y z G : ℕ → E)
    (hrec : ∀ k, Y k = z k + G k * Y (k+1))
    (hy : ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (Y k) ≤ C * (u k : ℝ))
    (t : ℕ → E) (ht : (Set.range t).Finite)
    (hlim : Tendsto (fun k => ((Y k / α ^ u k - t k : E) : ℂ)) atTop (𝓝 0))
    (hfreq : ∃ᶠ k in atTop, t k ≠ 0)
    (hG : Tendsto (fun k => (G k:ℂ)) atTop (𝓝 1))
    (hgrid : ∀ {U : Ultrafilter ℕ} (g : Frame U u) (L j : ℕ), j ≤ L →
      Row g α b L j → ∀ n, Approx (R g E) (S g E) (scale U α u (b^(L+1))) b n
        (Seam.mk U (fun k => z (k+j))) ∧
      Approx (R g E) (S g E) (scale U α u (b^(L+1))) b n
        (Seam.mk U (fun k => G (k+j)))) : False := by
  apply escape ha ha1 Y hy
  intro D hD
  have hb0 : 0 < b := by omega
  have hb' : (0:ℝ) < b := by exact_mod_cast hb0
  have hr : (1:ℝ) < a / (b:ℝ) := (one_lt_div hb').mpr (by exact_mod_cast hab)
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ((D:ℝ)^2) hr
  rw [div_pow, lt_div_iff₀ (pow_pos hb' N)] at hN
  have hh : D^2 * b^N < a^N := by exact_mod_cast hN
  cases N with
  | zero => simp at hh; omega
  | succ L =>
    have hs : ∃ᶠ k in atTop, t (k+(L+1)) ≠ 0 := by
      rw [← map_add_atTop_eq_nat (L+1), frequently_map] at hfreq
      exact hfreq
    obtain ⟨U,g,hn⟩ := select_frame (f := fun k => t (k+(L+1))) hu hp hs
    refine ⟨U,g,b^L,b,a^(L+1),pow_pos hb0 _,hb0,?_,?_,?_⟩
    · intro h
      have h1 : b ∣ 1 := by
        simpa using (hc.symm.pow_right (L+1)).dvd_of_dvd_mul_left
          (show b ∣ a^(L+1)*1 by simpa using h)
      have := Nat.le_of_dvd Nat.one_pos h1
      omega
    · rw [← mul_assoc, mul_comm b, mul_assoc, ← pow_succ']
      exact hh
    rw [← pow_succ']
    let T := scale U α u (b^(L+1))
    let W := a^(L+1)
    let V := fun i => Seam.mk U (fun k => Y (k+i))
    have hT : T ∈ S g E := scale_S g ha1 _
    have aux (i : ℕ) (h : i ≤ L+1) : Open (R g E) (S g E) T b W (V i) := by
      induction h using Nat.decreasingInduction with
      | self =>
        refine ⟨0, Approx.zero, ?_⟩
        rw [sub_zero]
        exact moving_lead g ha Y t ht hlim (L+1) hn
          (first_next g (row_data (L := L) g ha hb hl le_rfl).1)
      | of_succ i h ih =>
        have hstep : V i = Seam.mk U (fun k => z (k+i)) +
            Seam.mk U (fun k => G (k+i)) * V (i+1) := by
          unfold V
          rw [← map_mul, ← map_add]
          apply congrArg (Seam.mk U)
          funext k
          simpa only [Pi.mul_apply, Pi.add_apply, add_assoc] using hrec (k+i)
        have hi' : i ≤ L := by omega
        have hw := (row_data (L := L) g ha hb hl (Nat.le_succ_of_le hi')).2 hi'
        obtain ⟨hz,hg⟩ := hgrid g L i hi' hw (W+1)
        obtain ⟨_,hin,hne⟩ := unit_lim g (v := fun k => G (k+i))
          (hG.comp (tendsto_add_atTop_nat _)) one_ne_zero
        rw [hstep]
        exact Open.add_left hz (Open.mul_left hg ih (R_le_S g) hT hin hne)
    exact (aux 0 (Nat.zero_le _)).finish hT

end
end Star
