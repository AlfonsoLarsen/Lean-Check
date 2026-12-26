module

public import PolySeam.EffectiveSolver

@[expose] public section

/-! # Least finite search radius for the primary weights

For a valid nonempty family, test the two endpoint inequalities by raising
each to the degree of the corresponding polynomial. Both tests are over
the rationals. The proof of termination is erased during execution.
-/

namespace PolySeam.Effective
open Filter Topology

variable {ι : Type} [Fintype ι]

def radiusTest (a : PhaseInput ι) (T R : ℕ) : Prop :=
  ∀ i, a.power (i, -(R : ℤ)) ≤ (1 / (T : ℚ)) ^ a.d i ∧
    (T : ℚ) ^ a.d i < a.power (i, (R : ℤ))

instance (a : PhaseInput ι) (T R : ℕ) : Decidable (radiusTest a T R) := by
  unfold radiusTest
  infer_instance

omit [Fintype ι] in
theorem radiusTest_iff {a : PhaseInput ι} (ha : a.Valid) (T R : ℕ) :
    radiusTest a T R ↔
      ∀ i, a.w (i, -(R : ℤ)) ≤ 1 / (T : ℝ) ∧ (T : ℝ) < a.w (i, (R : ℤ)) := by
  unfold radiusTest
  refine forall_congr' fun i => ?_
  have hc : 0 < (a.c i : ℝ) := by exact_mod_cast ha.hc i
  have hp (k : ℤ) : 0 < a.w (i,k) :=
    lead_pos (Nat.cast_pos.mpr (Nat.zero_lt_one.trans ha.hb)) (ha.hd i) hc k
  rw [← Rat.cast_le (K := ℝ), ← Rat.cast_lt (K := ℝ), Rat.cast_pow, Rat.cast_pow,
    Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
    ← a.w_pow ha (i, -(R : ℤ)), ← a.w_pow ha (i, (R : ℤ)),
    pow_le_pow_iff_left₀ (hp _).le (by positivity) (ha.hd i).ne',
    pow_lt_pow_iff_left₀ (Nat.cast_nonneg T) (hp _).le (ha.hd i).ne']

theorem radius_exists {a : PhaseInput ι} (ha : a.Valid) (D L : ℕ) :
    ∃ R : ℕ, radiusTest a ((D+1)*L+20) R := by
  let T := (D+1)*L+20
  have hT : (0 : ℝ) < T := by unfold T; positivity
  have hpos : (0 : ℝ) < 1 / (T : ℝ) := by positivity
  apply Eventually.exists (f := atTop)
  simp only [radiusTest_iff ha]
  refine eventually_all.mpr fun i => ?_
  let d := a.d i
  let c := (a.c i : ℝ)
  let α := calendarRoot d (1 / c)
  let s := calendarRoot d (a.b : ℝ)
  have hd : 0 < d := ha.hd i
  have hc : 0 < c := by unfold c; exact_mod_cast ha.hc i
  have hs : 1 < s := calendarRoot_gt_one hd ha.hb
  have hα : 0 < α := Real.rpow_pos_of_pos (one_div_pos.mpr hc) _
  have hαd : α ^ d = 1 / c := calendarRoot_pow_degree hd (one_div_pos.mpr hc).le
  have hsd : s ^ d = (a.b : ℝ) := calendarRoot_pow_degree hd (Nat.cast_nonneg _)
  have ht : Tendsto (fun R : ℕ => (R : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlo := (calendarLead_small hd hα hs hαd hsd).comp (tendsto_neg_atTop_atBot.comp ht)
  have hhi := (calendarLead_large hd hα hs hαd hsd).comp ht
  filter_upwards [hlo.eventually_lt_const hpos, hhi.eventually (eventually_gt_atTop (T : ℝ))]
    with R hl hr
  exact ⟨hl.le, hr⟩

/-- The least radius for a valid nonempty input. For empty or invalid
inputs the fallback still tends to infinity with the requested precision. -/
def width (a : PhaseInput ι) (D L : ℕ) : ℕ :=
  if h : a.Valid ∧ 0 < Fintype.card ι then Nat.find (radius_exists h.1 D L) else L.log2

theorem width_endpoints {a : PhaseInput ι} (ha : a.Valid) (D L : ℕ) (i : ι) :
    a.w (i, -(width a D L : ℤ)) ≤ 1 / (↑((D+1)*L+20 : ℕ) : ℝ) ∧
      (↑((D+1)*L+20 : ℕ) : ℝ) < a.w (i, (width a D L : ℤ)) := by
  rw [width, dite_eq_left ⟨ha, Fintype.card_pos_iff.mpr ⟨i⟩⟩]
  exact (radiusTest_iff ha _ _).mp (Nat.find_spec (radius_exists ha D L)) i

/-- Minimality includes both endpoints, with equality allowed at the lower one. -/
theorem width_minimal [Nonempty ι] {a : PhaseInput ι} (ha : a.Valid) (D L R : ℕ)
    (hR : ∀ i, a.w (i, -(R : ℤ)) ≤ 1 / (↑((D+1)*L+20 : ℕ) : ℝ) ∧
      (↑((D+1)*L+20 : ℕ) : ℝ) < a.w (i, (R : ℤ))) :
    width a D L ≤ R := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [width, dite_eq_left ⟨ha, Fintype.card_pos_iff.mpr ⟨i⟩⟩]
  exact Nat.find_min' _ ((radiusTest_iff ha _ _).mpr hR)

theorem width_spec {a : PhaseInput ι} (ha : a.Valid) (D L : ℕ) :
    (∀ i (k : ℤ), k < -(width a D L : ℤ) →
      a.w (i,k) ≤ 1 / (↑((D+1)*L+20 : ℕ) : ℝ)) ∧
    ∀ i, (↑((D+1)*L+20 : ℕ) : ℝ) < a.w (i, (width a D L : ℤ)) := by
  refine ⟨?_, fun i => (width_endpoints ha D L i).2⟩
  intro i k hk
  have hmono : StrictMono (fun z : ℤ => a.w (i,z)) :=
    lead_strictMono (b := a.b) (c := a.c i) (by exact_mod_cast ha.hb) (ha.hd i)
        (by exact_mod_cast ha.hc i)
  exact (hmono hk).le.trans (width_endpoints ha D L i).1

theorem width_tendsto (a : PhaseInput ι) (D : ℕ) : Tendsto (width a D) atTop atTop := by
  refine tendsto_atTop.mpr fun R => ?_
  by_cases h : a.Valid ∧ 0 < Fintype.card ι
  · obtain ⟨i⟩ := Fintype.card_pos_iff.mp h.2
    have ha := h.1
    have hmono : StrictMono (fun z : ℤ => a.w (i,z)) :=
      lead_strictMono (b := a.b) (c := a.c i) (by exact_mod_cast ha.hb) (ha.hd i)
        (by exact_mod_cast ha.hc i)
    obtain ⟨m, hm⟩ := exists_nat_ge (a.w (i, (R : ℤ)))
    filter_upwards [eventually_ge_atTop m] with L hL
    have hT : m ≤ (D + 1) * L + 20 :=
      hL.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos D)).trans (Nat.le_add_right _ _))
    have hl := (hm.trans (Nat.cast_le.mpr hT)).trans_lt (width_endpoints ha D L i).2
    exact_mod_cast (hmono.lt_iff_lt.mp hl).le
  · filter_upwards [eventually_ge_atTop (2 ^ R)] with L hL
    rw [width, dite_eq_right h]
    exact (Nat.le_log2 ((pow_pos (by decide : 0 < (2 : ℕ)) R).trans_le hL).ne').mpr hL

end PolySeam.Effective
