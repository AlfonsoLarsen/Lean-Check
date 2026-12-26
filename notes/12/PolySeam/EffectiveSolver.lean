module
public import PolySeam.EffectiveSearch
public import PolySeam.EffectiveApprox

@[expose] public section

/-!
# A total precision search on finite rational input

The input tests use rational comparisons and finite enumeration. For valid
data with pairwise distinct labels, the convergence argument below supplies
the termination proof. Only the finite tests run during evaluation.
-/

namespace PolySeam.Effective

open Filter Topology Finset

variable {ι : Type} {a : PhaseInput ι}

/-- Exact single comparisons and approximations of both word sums. -/
def oracle (a : PhaseInput ι) : Oracle ι := ⟨a.same, a.aw, a.am⟩

theorem oracle_correct (ha : a.Valid) : Correct a.w a.m (oracle a) :=
  ⟨a.same_iff ha, a.aw_spec ha, a.am_spec ha⟩

private theorem behavior (ha : a.Valid) (i : ι) :
    Tendsto (lead a.b (a.d i) (a.c i)) atBot (𝓝 0) ∧
    Tendsto (lead a.b (a.d i) (a.c i)) atTop atTop ∧
    Tendsto (second a.b (a.d i) (a.c i)) atBot (𝓝 0) := by
  let d := a.d i
  let c := (a.c i : ℝ)
  let s := calendarRoot d (a.b : ℝ)
  let α := calendarRoot d (1 / c)
  have hd : 0 < d := ha.hd i
  have hc : 0 < c := by unfold c; exact_mod_cast ha.hc i
  have hs : 1 < s := calendarRoot_gt_one hd ha.hb
  have hsd : s ^ d = (a.b : ℝ) := calendarRoot_pow_degree hd (Nat.cast_nonneg _)
  have hα : 0 < α := Real.rpow_pos_of_pos (one_div_pos.mpr hc) _
  have hαd : α ^ d = 1 / c := calendarRoot_pow_degree hd (one_div_pos.mpr hc).le
  exact ⟨calendarLead_small hd hα hs hαd hsd, calendarLead_large hd hα hs hαd hsd,
    calendarSecond_small hd hα hs hαd hsd⟩

private theorem positive (ha : a.Valid) (x : ι × ℤ) : 0 < a.w x :=
  lead_pos (Nat.cast_pos.mpr (Nat.zero_lt_one.trans ha.hb))
    (ha.hd x.1) (by exact_mod_cast ha.hc x.1) x.2

private theorem labels (ha : a.Valid)
    (hinj : Function.Injective (fun i => (a.d i, a.c i))) :
    Function.Injective (fun x => (a.w x, a.m x)) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  obtain ⟨hd, hc, hk⟩ := labels_injective (k := k) (l := l) ha.hb (ha.hd i) (ha.hd j)
    (by exact_mod_cast ha.hc i : (0 : ℝ) < a.c i)
    (by exact_mod_cast ha.hc j : (0 : ℝ) < a.c j) (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact Prod.ext (hinj (Prod.ext hd (Rat.cast_inj.mp hc))) hk

variable [Fintype ι]

private theorem local_finite (ha : a.Valid) (u v : ℝ) (hu : 0 < u) :
    {x | u ≤ a.w x ∧ a.w x ≤ v}.Finite := by
  choose lo hlo using fun i => eventually_atBot.mp ((behavior ha i).1.eventually_lt_const hu)
  choose hi hhi using fun i =>
    eventually_atTop.mp ((behavior ha i).2.1.eventually (eventually_gt_atTop v))
  apply (Set.finite_iUnion
    (fun i => (Set.finite_Icc (lo i) (hi i)).image (Prod.mk i))).subset
  rintro ⟨i,k⟩ hk
  exact Set.mem_iUnion.mpr ⟨i, k,
    ⟨le_of_not_ge (fun h => (hlo i k h).not_ge hk.1),
      le_of_not_ge (fun h => (hhi i k h).not_ge hk.2)⟩, rfl⟩

private theorem secondary_small (ha : a.Valid) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, a.w x < δ → |a.m x| < ε := by
  choose lo hlo using fun i => eventually_atBot.mp ((behavior ha i).2.2.abs.eventually_lt_const
    (show |(0 : ℝ)| < ε by simpa using hε))
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, zero_lt_one, fun x => isEmptyElim x.1⟩
  obtain ⟨j, _, hmin⟩ := univ.exists_min_image (fun i => a.w (i, lo i)) univ_nonempty
  refine ⟨a.w (j, lo j), positive ha _, ?_⟩
  rintro ⟨i,k⟩ hk
  apply hlo i k
  have hmono := lead_strictMono (by exact_mod_cast ha.hb : (1 : ℝ) < a.b)
    (ha.hd i) (by exact_mod_cast ha.hc i : (0 : ℝ) < a.c i)
  exact (hmono.lt_iff_lt.mp (show a.w (i,k) < a.w (i, lo i) from hk.trans_le
    (hmin i (mem_univ _)))).le

instance (a : PhaseInput ι) : Decidable a.Valid :=
  decidable_of_iff (1 < a.b ∧ (∀ i, 0 < a.d i) ∧ (∀ i, 0 < a.c i))
    ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.hb, h.hd, h.hc⟩⟩

variable [DecidableEq ι]

/-- Precision is increased by a decimal digit at each trial. No assumption
of monotonicity of the acceptance test is made. -/
theorem feasible (ha : a.Valid)
    (hinj : Function.Injective (fun i => (a.d i, a.c i)))
    (D : ℕ) (R : ℕ → ℕ) (hr : Tendsto R atTop atTop) :
    ∃ j : ℕ, check (oracle a) D (10^j) (R (10^j)) := by
  have he := check_eventually (oracle_correct ha) (positive ha) (local_finite ha)
    (secondary_small ha) (fun i _ hε => ((behavior ha i).1.eventually_lt_const hε).exists)
    (labels ha hinj) D R hr
  exact ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (10:ℕ))).eventually he).exists

/-- The result is the first successful decimal precision. Invalid signatures
return zero. Full polynomial admissibility is a separate hypothesis. -/
def precision (a : PhaseInput ι) (D : ℕ) (R : ℕ → ℕ) (hr : Tendsto R atTop atTop) : ℕ :=
  if h : a.Valid ∧ Function.Injective (fun i => (a.d i, a.c i)) then
    10 ^ Nat.find (feasible h.1 h.2 D R hr)
  else 0

theorem precision_spec (ha : a.Valid)
    (hinj : Function.Injective (fun i => (a.d i, a.c i))) (D : ℕ) (R : ℕ → ℕ)
    (hr : Tendsto R atTop atTop) :
    check (oracle a) D (precision a D R hr) (R (precision a D R hr)) := by
  unfold precision
  rw [dite_eq_left ⟨ha, hinj⟩]
  exact Nat.find_spec (feasible ha hinj D R hr)

end PolySeam.Effective

#print axioms PolySeam.Effective.oracle_correct
#print axioms PolySeam.Effective.precision_spec
