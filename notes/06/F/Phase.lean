module

public import Mathlib
public import F.Sync

/-! A simultaneous choice of geometric phases. The only positive rational
relations with 1 that survive are equalities already visible on the approximating
sequence. Baire category on the closed subgroup of logarithmic phases replaces
an explicit description of the torus. -/

@[expose] public section
open Filter Topology Set

namespace Fred

variable {ι : Type} [Fintype ι]

/-- Choose a single progression so that a larger base cannot hit a selected power. -/
private theorem phase_step (b : ℕ) (hb : 2 ≤ b) (d : ι → ℕ) (hd : ∀ i, 2 ≤ d i) :
    ∃ M : ℕ, 0 < M ∧ ∀ (i : ι) (k l : ℕ), d i ^ k = b ^ (M * l + 1) → d i ≤ b := by
  classical
  have hw (i : ι) : ∃ n : ℕ, 0 < n ∧
      ((∃ k l : ℕ, d i ^ k = b ^ (l + 1)) → ∃ m : ℕ, d i ^ m = b ^ n) := by
    by_cases h : ∃ k l : ℕ, d i ^ k = b ^ (l + 1)
    · obtain ⟨k,l,h⟩ := h
      exact ⟨l + 1, Nat.succ_pos _, fun _ => ⟨k,h⟩⟩
    · exact ⟨1, by decide, fun h' => (h h').elim⟩
  choose n hn hn' using hw
  let M := ∏ i, n i
  refine ⟨M, Finset.prod_pos fun i _ => hn i, ?_⟩
  intro i k l he
  obtain ⟨m, hm⟩ := hn' i ⟨k,M * l,he⟩
  have hnM : n i ∣ M * l := dvd_mul_of_dvd_left
    (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) _
  obtain ⟨r,hr⟩ := hnM
  rw [pow_succ,hr,pow_mul,← hm,← pow_mul] at he
  have hdi : 1 < d i := hd i
  have hpos : 0 < d i ^ (m * r) := pow_pos (by omega) _
  have ht : d i ^ (m * r) < d i ^ k := by
    rw [he]
    exact lt_mul_of_one_lt_right hpos hb
  have hle : m * r + 1 ≤ k := (pow_right_strictMono₀ hdi).lt_iff_lt.mp ht
  have hle' := pow_le_pow_right₀ hdi.le hle
  rw [pow_succ, he] at hle'
  exact le_of_mul_le_mul_left hle' hpos

/-- Vanishing of the strict midpoint deficit forces equality on all active coordinates. -/
private theorem phase_eq (y z : ι → ℝ) (a : ι → ℚ) (ha : ∀ i, 0 ≤ a i)
    (he : (∑ i, (a i : ℝ) * Real.exp (z i)) +
         (∑ i, (a i : ℝ) * Real.exp (y i + y i - z i)) =
      (∑ i, (a i : ℝ) * Real.exp (y i)) + (∑ i, (a i : ℝ) * Real.exp (y i)))
    (i : ι) (hi : a i ≠ 0) : z i = y i := by
  by_contra hne
  have hchange (j : ι) :
      (a j : ℝ) * Real.exp (z j) + (a j : ℝ) * Real.exp (y j + y j - z j) =
      (a j : ℝ) * Real.exp (y j) *
        (Real.exp (z j - y j) + Real.exp (y j - z j)) := by
    rw [mul_add, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
        add_sub_cancel, ← add_sub_assoc]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at he
  refine (ne_of_lt ?_) he.symm
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · rw [hchange, ← mul_two]
    have ha' : (0 : ℝ) ≤ a j := by exact_mod_cast ha j
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha' (Real.exp_pos _).le)
    linarith [Real.add_one_le_exp (y j - z j), Real.add_one_le_exp (z j - y j)]
  · rw [hchange, ← mul_two]
    have ha' : (0 : ℝ) < a i := by exact_mod_cast lt_of_le_of_ne (ha i) (Ne.symm hi)
    apply mul_lt_mul_of_pos_left _ (mul_pos ha' (Real.exp_pos _))
    linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hne), Real.add_one_le_exp (y i - z i)]

private theorem phase_generic (H : AddSubgroup (ι → ℝ)) (b : ℝ) :
    ∃ y : H.topologicalClosure,
      ∀ z : ℕ → H.topologicalClosure, Tendsto z atTop (𝓝 y) →
      ∀ a : ι → ℚ, (∀ i, 0 ≤ a i) →
        (∑ i, (a i : ℝ) * Real.exp (y.val i)) = b →
        ∀ i, a i ≠ 0 → ∀ᶠ k in atTop, (z k).val i = y.val i := by
  classical
  let K := H.topologicalClosure
  let : CompleteSpace K := H.isClosed_topologicalClosure.completeSpace_coe
  let E : (ι → ℚ) → Set K := fun a => {y | (∑ i, (a i : ℝ) * Real.exp (y.val i)) = b}
  have hc (a : ι → ℚ) : IsClosed (E a) := by
    apply isClosed_eq _ continuous_const
    exact continuous_finsetSum _ fun i _ => continuous_const.mul
      (Real.continuous_exp.comp ((continuous_apply i).comp continuous_subtypeVal))
  have hd : Dense (⋂ a, (frontier (E a))ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
      (fun a => interior_eq_empty_iff_dense_compl.mp (interior_frontier (hc a)))
  obtain ⟨y,hy⟩ := hd.nonempty
  refine ⟨y, ?_⟩
  intro z hz a ha he i hi
  have hy' : y ∈ interior (E a) := by
    by_contra hf
    exact (Set.mem_iInter.mp hy a) ⟨subset_closure he, hf⟩
  have hE := mem_interior_iff_mem_nhds.mp hy'
  have hrev : Tendsto (fun k => y + y - z k) atTop (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y + y)).sub hz
  filter_upwards [hz.eventually hE,hrev.eventually hE] with k hk hk'
  exact phase_eq y.val (z k).val a ha
    ((congrArg₂ (· + ·) (show (∑ j, (a j : ℝ) * Real.exp ((z k).val j)) = b from hk)
      (show (∑ j, (a j : ℝ) * Real.exp (y.val j + y.val j - (z k).val j)) = b from hk')).trans
        (congrArg₂ (· + ·) he he).symm) i hi


/-- All integral combinations of the logarithmic periods and one common shift. -/
private noncomputable def phaseGrp (B : ℕ) (d : ι → ℕ) : AddSubgroup (ι → ℝ) where
  carrier := {x | ∃ (n : ℤ) (m : ι → ℤ), ∀ i,
    x i = (m i : ℝ) * Real.log (d i) - (n : ℝ) * Real.log B}
  zero_mem' := ⟨0, fun _ => 0, by simp⟩
  add_mem' := by
    rintro x y ⟨n,m,h⟩ ⟨n',m',h'⟩
    refine ⟨n+n',fun i => m i + m' i,fun i => ?_⟩
    simp only [Pi.add_apply, h, h', Int.cast_add]
    ring
  neg_mem' := by
    rintro x ⟨n,m,h⟩
    refine ⟨-n,fun i => -m i,fun i => ?_⟩
    simp only [Pi.neg_apply, h, Int.cast_neg]
    ring

private theorem phase_return (B : ℕ) (hB : 2 ≤ B) (d : ι → ℕ) (hd : ∀ i, 2 ≤ d i) :
    ∃ (n : ℕ → ℕ) (m : ι → ℕ → ℕ), Tendsto n atTop atTop ∧
      (∀ i, Tendsto (m i) atTop atTop) ∧ Tendsto (fun k i =>
       (m i k : ℝ) * Real.log (d i) - (n k : ℝ) * Real.log B) atTop (𝓝 (0 : ι → ℝ)) := by
  let d' : Option ι → ℕ := (Option.elim · B d)
  have hd' : ∀ i, 2 ≤ d' i := by
    rintro (_|i)
    · exact hB
    · exact hd i
  obtain ⟨u, m, _, hu, hm, ht⟩ := sync d' hd'
  refine ⟨m none, fun i => m (some i), hm none,fun i => hm (some i),?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  have h := ((ht (some i)).log (by norm_num)).sub ((ht none).log (by norm_num))
  rw [sub_self] at h
  apply h.congr'
  refine Eventually.of_forall fun k => ?_
  have hdpos : 0 < (d i : ℝ) := by exact_mod_cast (by have := hd i; omega : 0 < d i)
  have hBpos : 0 < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hup : 0 < (u k : ℝ) := by exact_mod_cast (hu k)
  change Real.log ((d i : ℝ) ^ m (some i) k / ↑(u k)) -
        Real.log ((B : ℝ) ^ m none k / ↑(u k)) = _
  rw [Real.log_div (pow_pos hdpos _).ne' hup.ne',
      Real.log_div (pow_pos hBpos _).ne' hup.ne', Real.log_pow, Real.log_pow]
  ring

private theorem phase_approx (B : ℕ) (hB : 2 ≤ B) (d : ι → ℕ) (hd : ∀ i, 2 ≤ d i)
    (y : (phaseGrp B d).topologicalClosure) :
    ∃ (n : ℕ → ℕ) (m : ι → ℕ → ℕ), Tendsto n atTop atTop ∧
      (∀ i, Tendsto (m i) atTop atTop) ∧ Tendsto (fun k i =>
       (m i k : ℝ) * Real.log (d i) - (n k : ℝ) * Real.log B) atTop (𝓝 y.val) := by
  let points (N : ℕ) : Set (ι → ℝ) := {f | ∃ (n : ℕ) (m : ι → ℕ), N ≤ n ∧
      (∀ i, N ≤ m i) ∧ ∀ i, f i = (m i : ℝ) * Real.log (d i) - (n : ℝ) * Real.log B}
  obtain ⟨n,m,hn,hm,ht⟩ := phase_return B hB d hd
  have hy (N : ℕ) : y.val ∈ closure (points N) := by
    refine closure_minimal (s := (phaseGrp B d : Set (ι → ℝ))) ?_ isClosed_closure y.property
    rintro f ⟨v,w,hw⟩
    have ht' := (tendsto_const_nhds (x := f)).add ht
    rw [add_zero] at ht'
    apply mem_closure_of_tendsto ht'
    have hmw : ∀ᶠ k in atTop, ∀ i, N + (-(w i)).toNat ≤ m i k :=
      eventually_all.mpr fun i => (hm i).eventually (eventually_ge_atTop _)
    filter_upwards [hn.eventually (eventually_ge_atTop (N + (-v).toNat)), hmw] with k hk hk'
    refine ⟨(v + (n k : ℤ)).toNat, fun i => (w i + (m i k : ℤ)).toNat,
      by omega, fun i => by dsimp only; have := hk' i; omega, ?_⟩
    intro i
    have := hk' i
    have hv' : ((v + (n k : ℤ)).toNat : ℝ) = (v : ℝ) + ↑(n k) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      rfl
    have hw' : ((w i + (m i k : ℤ)).toNat : ℝ) = (w i : ℝ) + ↑(m i k) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      rfl
    rw [Pi.add_apply, hw, hv', hw']
    ring
  have heach (N : ℕ) : ∃ (n : ℕ) (m : ι → ℕ), N ≤ n ∧ (∀ i, N ≤ m i) ∧
      dist (fun i => (m i : ℝ) * Real.log (d i) - (n : ℝ) * Real.log B) y.val <
      1 / ((N : ℝ) + 1) := by
    obtain ⟨z,⟨k,w,hk,hw,hz⟩,hz'⟩ :=
      Metric.mem_closure_iff.mp (hy N) _ (by positivity : 0 < 1 / ((N : ℝ) + 1))
    rw [dist_comm, funext hz] at hz'
    exact ⟨k,w,hk,hw,hz'⟩
  choose k w hk hw hdist using heach
  refine ⟨k,fun i t => w t i,tendsto_atTop_mono hk tendsto_id,
    fun i => tendsto_atTop_mono (fun t => hw t i) tendsto_id, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hε)] with t h
  exact (hdist t).trans h


/-- Simultaneous limiting phases relative to a prescribed base. Every nonnegative
rational combination of limiting ratios equal to one uses only terms whose ratios
are eventually exact. An active base cannot exceed the prescribed base if an
integral shift of its power gives exactly the selected power. -/
theorem phase (b : ℕ) (hb : 2 ≤ b) (d : ι → ℕ) (hd : ∀ i, 2 ≤ d i) :
    ∃ (n : ℕ → ℕ) (m : ι → ℕ → ℕ) (x : ι → ℝ),
      Tendsto n atTop atTop ∧ (∀ i, Tendsto (m i) atTop atTop) ∧ (∀ i, 0 < x i) ∧
      (∀ i, Tendsto (fun k => (d i : ℝ) ^ (m i k) / (b : ℝ) ^ (n k)) atTop (𝓝 (x i))) ∧
      ∀ a : ι → ℚ, (∀ i, 0 ≤ a i) → (∑ i, (a i : ℝ) * x i) = 1 →
        ∀ i, a i ≠ 0 →
          (∀ᶠ k in atTop, (d i : ℝ) ^ (m i k) / (b : ℝ) ^ (n k) = x i) ∧
          (∀ j : ℤ, x i * (d i : ℝ)^j = 1 → d i ≤ b) := by
  obtain ⟨M,hM,havoid⟩ := phase_step b hb d hd
  let B := b ^ M
  have hB : 2 ≤ B := hb.trans (le_self_pow₀ (by omega) hM.ne')
  have hbp : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hdpos (i : ι) : (0 : ℝ) < d i := by
    exact_mod_cast (by have := hd i; omega : 0 < d i)
  let H := phaseGrp B d
  obtain ⟨y,hy⟩ := phase_generic H b
  obtain ⟨v,m,hv,hm,ht⟩ := phase_approx B hB d hd y
  let n := fun k => M * v k + 1
  let x := fun i => Real.exp (y.val i) / (b : ℝ)
  let z : ℕ → H.topologicalClosure := fun k =>
    ⟨fun i => (m i k : ℝ) * Real.log (d i) - (v k : ℝ) * Real.log B,
      H.le_topologicalClosure ⟨v k,fun i => m i k,by simp⟩⟩
  have hz : Tendsto z atTop (𝓝 y) := tendsto_subtype_rng.mpr ht
  have hzexp (i : ι) (k : ℕ) :
      Real.exp ((z k).val i) / (b : ℝ) = (d i : ℝ) ^ (m i k) / (b : ℝ) ^ (n k) := by
    dsimp only [z,n]
    rw [Real.exp_sub, Real.exp_natCast_mul, Real.exp_natCast_mul, Real.exp_log (hdpos i),
        Real.exp_log hBpos, div_div, pow_succ, pow_mul]
    simp [B]
  have hn : Tendsto n atTop atTop := by
    apply tendsto_atTop_mono _ hv
    intro k
    exact (Nat.le_mul_of_pos_left _ hM).trans (Nat.le_succ _)
  refine ⟨n,m,x,hn,hm,fun i => div_pos (Real.exp_pos _) hbp,?_,?_⟩
  · intro i
    have hz' : Tendsto (fun k => (z k).val i) atTop (𝓝 (y.val i)) :=
      tendsto_pi_nhds.mp (tendsto_subtype_rng.mp hz) i
    exact (((Real.continuous_exp.tendsto _).comp hz').div_const (b : ℝ)).congr'
      (Eventually.of_forall (hzexp i))
  · intro a ha he i hi
    have he' : (∑ i, (a i : ℝ) * Real.exp (y.val i)) = (b : ℝ) := by
      simp only [x, ← mul_div_assoc, ← Finset.sum_div] at he
      exact (div_eq_one_iff_eq hbp.ne').mp he
    have heq : ∀ᶠ k in atTop, (d i : ℝ) ^ (m i k) / (b : ℝ) ^ (n k) = x i := by
      filter_upwards [hy z hz a ha he' i hi] with k hk
      rw [← hzexp, hk]
    refine ⟨heq, ?_⟩
    intro j hj
    obtain ⟨k,hk,hkj⟩ := (heq.and ((hm i).eventually (eventually_ge_atTop (-j).toNat))).exists
    let l := ((m i k : ℤ) + j).toNat
    have hl : (l : ℤ) = (m i k : ℤ) + j := Int.toNat_of_nonneg (by omega)
    rw [← hk, div_mul_eq_mul_div] at hj
    have hj' := (div_eq_one_iff_eq (pow_pos hbp (n k)).ne').mp hj
    rw [← zpow_natCast, ← zpow_add₀ (hdpos i).ne', ← hl, zpow_natCast] at hj'
    apply havoid i l (v k)
    exact_mod_cast hj'

#print axioms phase

end Fred

