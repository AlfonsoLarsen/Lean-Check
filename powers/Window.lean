module
public import Collect

@[expose] public section

/-! # Uniform separation for finite sets of powers

A word converging to the marked limit along the hyperfilter has only
marked slots, by projection and descending induction on the powers.
-/

open Filter Topology Finset DigitalSeam Seam.Window
noncomputable section
namespace PowerSeam

private theorem common_radical (S : Finset ℕ) (hs : ∀ n ∈ S, 0 < n) :
    ∃ D : ℕ, 0 < D ∧ (∀ n ∈ S, 0 < n ∧ n ∣ D) ∧ ∃ x : ℝ, x^D = 10 ∧ 0 < x := by
  let D := ∏ n ∈ S, n
  have hD : 0 < D := Finset.prod_pos hs
  refine ⟨D, hD, ?_, (10:ℝ) ^ ((D:ℝ)⁻¹),
    Real.rpow_inv_natCast_pow (by norm_num) hD.ne', Real.rpow_pos_of_pos (by norm_num) _⟩
  intro n hn
  exact ⟨hs n hn, ∏ i ∈ S.erase n, i, (Finset.mul_prod_erase S (fun i => i) hn).symm⟩

variable {D : ℕ} {x : ℝ}

private def markValue (hD : 0 < D) (x : ℝ) (S : Finset ℕ) (t : ℕ → ℕ) : ℝ :=
  ∑ n ∈ S, ((n:ℝ) * zweight (marks 0 (t n))) * x^(coord hD n).val

private theorem mark_projection (hD : 0 < D) (x : ℝ) (S : Finset ℕ) (t : ℕ → ℕ) :
    (∑ i : Fin D, (targetCoord hD S t i : ℝ) * x^i.val) = markValue hD x S t := by
  simp only [targetCoord, Rat.cast_sum, Finset.sum_mul, markValue]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [Finset.sum_eq_single_of_mem (coord hD n) (mem_univ _)]
  · simp [qweight_real]
  · intro i _ hi
    simp [Ne.symm hi]

private theorem mark_limit (hD : 0 < D) (hx : x^D = 10) (xp : 0 < x)
    (n : ℕ) (hn : 0 < n) (hd : n ∣ D) (j : ℕ) :
    Tendsto (fun N => (Seam.len (n-1) (mark n N j) : ℝ) / Seam.scale N)
      atTop (𝓝 ((n:ℝ) * x^(coord hD n).val * (10:ℝ)^j)) := by
  have he : (x^(coord hD n).val)^(n-1+1) = (10:ℝ)^(if n = 1 then 0 else (1:ℕ)) := by
    rw [Nat.sub_add_cancel hn, ← pow_mul]
    by_cases hz : n = 1
    · subst n
      simp [coord]
    · have hn' : 1 < n := by omega
      simp only [coord, dite_eq_left hn', Nat.div_mul_cancel hd, ite_eq_right hz, hx, pow_one]
  have hc : ((n-1:ℕ):ℝ)+1 = (n:ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
  simpa only [mark, shift, ← Int.natCast_add, Int.toNat_natCast, zpow_natCast, hc,
    Nat.sub_add_cancel hn] using
    len_lim_z (n-1) (if n = 1 then 0 else 1) (x^(coord hD n).val) (by positivity) he (j:ℤ)

private theorem row_mark_limit (hD : 0 < D) (hx : x^D = 10) (xp : 0 < x)
    (n : ℕ) (hn : 0 < n) (hd : n ∣ D) (b : ℕ) :
    Tendsto (fun N => (rowTarget n N b : ℝ) / Seam.scale N)
      atTop (𝓝 (((n:ℝ) * zweight (marks 0 b)) * x^(coord hD n).val)) := by
  rw [marks_sum, mul_right_comm, Finset.mul_sum]
  simp only [rowTarget, Nat.cast_sum, Finset.sum_div]
  exact tendsto_finsetSum _ (fun i _ => mark_limit hD hx xp n hn hd i.val)

private theorem target_limit (hD : 0 < D) (hx : x^D = 10) (xp : 0 < x)
    (S : Finset ℕ) (hs : ∀ n ∈ S, 0 < n ∧ n ∣ D) (t : ℕ → ℕ) :
    Tendsto (fun N => (target S N t : ℝ) / Seam.scale N)
      atTop (𝓝 (markValue hD x S t)) := by
  unfold markValue
  rw [← Finset.sum_coe_sort S (fun n => ((n:ℝ)*zweight (marks 0 (t n))) * x^(coord hD n).val)]
  simp only [target, Nat.cast_sum, Finset.sum_div]
  exact tendsto_finsetSum _ (fun n _ =>
    row_mark_limit hD hx xp n.val (hs _ n.property).1 (hs _ n.property).2 (t n.val))

theorem target_bound (S : Finset ℕ) (hs : ∀ n ∈ S, 0 < n) (t : ℕ → ℕ) :
    ∃ M : ℕ, ∀ᶠ N : ℕ in atTop, target S N t ≤ M * Seam.scale N := by
  obtain ⟨D,hD,hd,x,hx,xp⟩ := common_radical S hs
  obtain ⟨M,hM⟩ := exists_nat_gt (markValue hD x S t)
  refine ⟨M, ?_⟩
  filter_upwards [(target_limit hD hx xp S hd t).eventually_lt_const hM, scale_pos]
    with N hN hpos
  have hh := (div_lt_iff₀ hpos).mp hN
  exact_mod_cast hh.le

private theorem uniform_match (hD : 0 < D) (hx : x^D = 10) (xp : 0 < x)
    (S : Finset ℕ) (hs : ∀ n ∈ S, 0 < n ∧ n ∣ D) (c : ℕ)
    (e t : ℕ → ℕ) (hp : DescLex S e t)
    (N : ℕ → ℕ) (hN : Tendsto N U atTop) (w : ∀ k, Word S c (N k) e)
    (hw : Tendsto (fun k => (expo (w k) : ℝ) / Seam.scale (N k)) U (𝓝 (markValue hD x S t))) :
    ∀ᶠ k in U, expo (w k) = target S (N k) t ∧ (∀ n ∈ S, e n = t n) ∧
        (∀ n i, 0 < (w k n i).val) := by
  classical
  let f (n : ↥S) (i : Fin (e n.val)) (k : ℕ) := (w k n i).val
  have hbd := hw.eventually_lt_const (lt_add_one (markValue hD x S t))
  have hb (n : ↥S) (i : Fin (e n.val)) : ∀ᶠ k in U,
      (Seam.len (n.val-1) (f n i k) : ℝ) / Seam.scale (N k) ≤ markValue hD x S t + 1 := by
    filter_upwards [hbd] with k hk
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hk.le
    have hh : Seam.len (n.val-1) (f n i k) ≤ expo (w k) := by
      refine le_trans (Finset.single_le_sum
        (f := fun i => Seam.len (n.val-1) (f n i k)) (fun _ _ => Nat.zero_le _) (mem_univ i)) ?_
      exact Finset.single_le_sum
        (f := fun r : ↥S => ∑ j : Fin (e r.val), Seam.len (r.val-1) (f r j k))
        (fun _ _ => Nat.zero_le _) (mem_univ n)
    exact_mod_cast hh
  have rows (n : ↥S) := PowerSeam.collect hD hx xp n.val (hs _ n.property).1
    (hs _ n.property).2 N hN (e n.val) (f n) (markValue hD x S t + 1) (hb n)
  choose B hsupp hcnt hlim hlock using rows
  let A (n : ℕ) : Fin D → List ℤ := if hn : n ∈ S then B ⟨n,hn⟩ else fun _ => []
  have hA (n : ↥S) : A n.val = B n := by simp [A,n.property]
  have hcoord : (∑ i : Fin D, (wordCoord S A i : ℝ) * x^i.val) =
      ∑ n : ↥S, ∑ i : Fin D, ((n.val:ℝ) * zweight (B n i)) * x^i.val := by
    simp only [wordCoord, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, qweight_real,
      Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_coe_sort S
      (fun n => ∑ i : Fin D, ((n:ℝ) * zweight (A n i)) * x^i.val)]
    exact Finset.sum_congr rfl fun n _ => by rw [hA n]
  have htotal : Tendsto (fun k => (expo (w k) : ℝ) / Seam.scale (N k))
      U (𝓝 (∑ i : Fin D, (wordCoord S A i : ℝ) * x^i.val)) := by
    rw [hcoord]
    apply (tendsto_finsetSum (univ : Finset ↥S) (fun n _ => hlim n)).congr'
    exact Eventually.of_forall fun k => by simp only [expo, f, Nat.cast_sum, Finset.sum_div]
  have heq : (∑ i : Fin D, (wordCoord S A i : ℝ) * x^i.val) =
      ∑ i : Fin D, (targetCoord hD S t i : ℝ) * x^i.val :=
    (tendsto_nhds_unique htotal hw).trans (mark_projection hD x S t).symm
  have iso := isolation hD hx S e t A hs
    (by
      intro n hn
      rw [show A n = B ⟨n,hn⟩ from hA ⟨n,hn⟩]
      exact hsupp ⟨n,hn⟩)
    (by
      intro n hn
      rw [show A n = B ⟨n,hn⟩ from hA ⟨n,hn⟩]
      exact hcnt ⟨n,hn⟩) hp heq
  have locks (n : ↥S) := hlock n (t n.val) (iso n.val n.property).1
    (by rw [← hA n]; exact (iso n.val n.property).2.1)
  filter_upwards [Filter.eventually_all.mpr locks] with k hk
  refine ⟨?_, fun n hn => (iso n hn).1, fun n => (hk n).2⟩
  unfold expo target
  exact Finset.sum_congr rfl fun n _ => (hk n).1

/-- A uniform gap outside the exact marked words. -/
theorem window (S : Finset ℕ) (hs : ∀ n ∈ S, 0 < n) (c : ℕ)
    (e t : ℕ → ℕ) (hp : DescLex S e t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop, ∀ w : Word S c N e,
      (expo w = target S N t ∧ (∀ n ∈ S, e n = t n) ∧ (∀ n i, 0 < (w n i).val)) ∨
      ε * (Seam.scale N : ℝ) ≤ |(expo w : ℝ) - (target S N t : ℝ)| := by
  obtain ⟨D,hD,hd,x,hx,xp⟩ := common_radical S hs
  by_contra h
  have bad : ∀ k : ℕ, ∃ N : ℕ, k ≤ N ∧ ∃ w : Word S c N e,
      ¬ (expo w = target S N t ∧ (∀ n ∈ S, e n = t n) ∧ (∀ n i, 0 < (w n i).val)) ∧
      |(expo w : ℝ) - (target S N t : ℝ)| < (1 / ((k:ℝ) + 1)) * Seam.scale N := by
    intro k
    by_contra he
    refine h ⟨1 / ((k:ℝ) + 1), by positivity, eventually_atTop.mpr ⟨k, ?_⟩⟩
    intro N hn w
    by_contra hnw
    exact he ⟨N, hn, w, fun h' => hnw (.inl h'), lt_of_not_ge fun h' => hnw (.inr h')⟩
  choose N hn w hbad hsmall using bad
  have hN : Tendsto N U atTop :=
    (tendsto_atTop_mono hn tendsto_id).mono_left Nat.hyperfilter_le_atTop
  have hzero : Tendsto (fun k => (expo (w k) : ℝ) / Seam.scale (N k) -
      (target S (N k) t : ℝ) / Seam.scale (N k)) U (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr ?_
    have hlim : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 1)) U (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [hN.eventually scale_pos] with k hpos
    simp only [Function.comp_apply, ← sub_div, abs_div, abs_of_pos hpos]
    exact (div_le_iff₀ hpos).mpr (hsmall k).le
  have he : Tendsto (fun k => (expo (w k) : ℝ) / Seam.scale (N k)) U (𝓝 (markValue hD x S t)) := by
    simpa only [Function.comp_def, zero_add, sub_add_cancel]
      using hzero.add ((target_limit hD hx xp S hd t).comp hN)
  obtain ⟨k, hk⟩ := (uniform_match hD hx xp S hd c e t hp N hN w he).exists
  exact hbad k hk

end PowerSeam
end

#print axioms PowerSeam.target_bound
#print axioms PowerSeam.window
