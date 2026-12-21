module
public import Star.Profile

/-! A varying grid need only acquire arbitrarily late new denominators. -/
@[expose] public section
open Seam Filter Topology Kepler.Moving Height
namespace Star
noncomputable section

theorem powers_profile_core : PowersProfileGoal := by
  intro E inst u N hu hp hN hf α ha ha1 Y hrec hy hlim
  let v := u ∘ N
  obtain ⟨C,hC,hY⟩ := hy
  refine escape (u := v) ha ha1 (Y ∘ N) ⟨C,hC,fun k => hY (N k)⟩ ?_
  intro D hD
  obtain ⟨q,t,J,w,hq,ht,hgap,hnd,hold,hprof⟩ := hf D hD
  obtain ⟨U,g⟩ := default_frame (hu.comp hN) (fun k => hp (N k))
  refine ⟨U,g,q,t,w J,hq,ht,hnd,hgap,?_⟩
  let T := scale U α v (t*q)
  let V := fun i => Seam.mk U (fun k => Y (N k+i))
  have hT : T ∈ S g E := scale_S g ha1 _
  have aux (i : ℕ) (h : i ≤ J) : Open (R g E) (S g E) T t (w J) (V i) := by
    induction h using Nat.decreasingInduction with
    | self =>
      obtain ⟨c,hc,hne,he⟩ := profile_factor g ha (Nat.mul_pos ht hq) (hprof J le_rfl)
      have hi : Initial (S g E) T (w J) (Seam.mk U (fun k => α ^ u (N k+J))) :=
        ⟨c, R_le_S g hc, hne, R_le_S g (inv_R g hc),0,(S g E).zero_mem,by simpa using he⟩
      refine ⟨0,Approx.zero,?_⟩
      rw [sub_zero]
      exact initial_ratio g (y := fun k => Y (N k+J)) (x := fun k => α ^ u (N k+J))
        (hlim.comp ((tendsto_add_atTop_nat J).comp hN.tendsto_atTop))
        one_ne_zero (fun _ => pow_ne_zero _ ha) hi
    | of_succ i h ih =>
      obtain ⟨c,hc,_,he⟩ := profile_factor g ha (Nat.mul_pos ht hq) (hprof i (by omega))
      have hstep : V i = T^(w i) * c + V (i+1) := by
        unfold V T
        rw [← he,← map_add]
        apply congrArg (Seam.mk U)
        funext k
        simpa only [Pi.add_apply,add_assoc] using hrec (N k+i)
      rw [hstep]
      exact Open.add_left (Approx.weight (hold i h) hc) ih
  exact (aux 0 (Nat.zero_le _)).finish hT

/-- A rational profile going to infinity is sufficient if its denominators
are not all divisors of one fixed integer. -/
theorem fresh_of_unbounded {u N : ℕ → ℕ} (ρ : ℕ → ℝ)
    (hl : ∀ j, Tendsto (fun k => (u (N k+j) : ℝ) / u (N k)) atTop (𝓝 (ρ j)))
    (hr : ∀ j, ∃ x y : ℕ, 0 < y ∧ ρ j = (x:ℝ)/y)
    (htop : Tendsto ρ atTop atTop)
    (hun : ∀ q : ℕ, 0 < q → ∃ j, ¬ ∃ m : ℕ, ρ j = (m:ℝ)/q) :
    Fresh u N := by
  classical
  choose x y hy hx using hr
  intro D _
  obtain ⟨A,hA⟩ := eventually_atTop.mp (htop.eventually (eventually_gt_atTop ((D:ℝ)^2)))
  let q := ∏ i ∈ Finset.range A, y i
  have hq : 0 < q := Finset.prod_pos fun i _ => hy i
  let J := Nat.find (hun q hq)
  have hJ : ¬ ∃ m : ℕ, ρ J = (m:ℝ)/q := Nat.find_spec (hun q hq)
  have hJA : A ≤ J := by
    by_contra! h
    obtain ⟨d,hd⟩ : y J ∣ q := Finset.dvd_prod_of_mem y (Finset.mem_range.mpr h)
    have hd0 : 0 < d := Nat.pos_of_ne_zero (fun hz => by rw [hd,hz,mul_zero] at hq;omega)
    apply hJ
    refine ⟨x J * d, ?_⟩
    rw [hx,hd,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hd0.ne')]
  have hsmall : ∀ j : ℕ, ∃ m : ℕ, j < J → ρ j = (m:ℝ)/q := by
    intro j
    by_cases h : j < J
    · obtain ⟨m,hm⟩ := not_not.mp (Nat.find_min (hun q hq) h)
      exact ⟨m,fun _ => hm⟩
    · exact ⟨0,fun hh => (h hh).elim⟩
  choose m hm using hsmall
  let t := y J
  let w (i : ℕ) := if i = J then x J * q else t * m i
  have ht : 0 < t := hy J
  have hw (j : ℕ) (hj : j ≤ J) : ρ j = (w j : ℝ)/(↑(t*q : ℕ):ℝ) := by
    rcases hj.eq_or_lt with rfl|h
    · simp only [w, ite_true, Nat.cast_mul, t, hx]
      exact (mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hq.ne')).symm
    · rw [hm j h]
      simp only [w, ite_eq_right h.ne,Nat.cast_mul]
      exact (mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr ht.ne')).symm
  refine ⟨q,t,J,w,hq,ht,?_,?_,?_,fun j hj => by rw [← hw j hj];exact hl j⟩
  · have h := hA J hJA
    rw [hw J le_rfl,lt_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos ht hq))] at h
    rw [show t * (D^2*q) = D^2 * (t*q) by ring]
    exact_mod_cast h
  · rintro ⟨d,hd⟩
    apply hJ
    refine ⟨d,?_⟩
    rw [hw J le_rfl,hd,Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr ht.ne')]
  · intro j hj
    exact ⟨m j, ite_eq_right hj.ne⟩

end
end Star
