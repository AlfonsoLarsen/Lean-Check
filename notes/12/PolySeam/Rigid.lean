module
public import PolySeam.Rigidity

@[expose] public section

/-! # Selecting isolated sums of two-term labels

A positive weight has only finitely many labels in any closed interval
bounded away from zero. Assume the second coordinate tends uniformly to
zero with the first. A bounded-length list whose pair of sums is close
enough to a fixed target then contains a sublist summing to that target
exactly. This finitary observation permits adding one small term at a time.
-/

namespace PolySeam

section Extraction
variable {α : Type} {w m : α → ℝ}

private theorem uniform_pos {S : Set α} (hS : S.Finite) (r : α → ℝ)
    (hr : ∀ x, 0 < r x) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, δ ≤ r x := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨x, _, hx⟩ :=
      hS.toFinset.exists_min_image r (hS.toFinset_nonempty.mpr hs)
    exact ⟨r x, hr x, fun y hy => hx y (hS.mem_toFinset.mpr hy)⟩
  · exact ⟨1, zero_lt_one, fun y hy => False.elim (hs ⟨y, hy⟩)⟩

private theorem abs_sum_bound {f : α → ℝ} {ρ : ℝ} (v : List α)
    (h : ∀ x ∈ v, |f x| ≤ ρ) : |(v.map f).sum| ≤ (v.length : ℝ) * ρ := by
  induction v with
  | nil => simp
  | cons x v ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact (abs_add_le _ _).trans (by linarith)

private theorem weight_le_sum (hw : ∀ x, 0 < w x) {v : List α} {x : α}
    (hx : x ∈ v) : w x ≤ (v.map w).sum := by
  refine List.single_le_sum ?_ _ (List.mem_map_of_mem hx)
  intro y hy
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
  exact (hw z).le

/-- A nonzero limit forces a term in one fixed compact interval. -/
private theorem substantial_term (hw : ∀ x, 0 < w x)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, w x < δ → |m x| < ε)
    (n : ℕ) {a b : ℝ} (hab : 0 < |a| + |b|) :
    ∃ ρ η : ℝ, 0 < ρ ∧ 0 < η ∧ ∀ v : List α, v.length ≤ n →
      |(v.map w).sum - a| < ρ → |(v.map m).sum - b| < ρ →
      ∃ x ∈ v, η ≤ w x ∧ w x ≤ a + ρ := by
  let ρ := (|a| + |b|) / (2 * ((n : ℝ) + 1))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρeq : 2 * ((n : ℝ) + 1) * ρ = |a| + |b| :=
    mul_div_cancel₀ _ (by positivity)
  obtain ⟨δ, hδ, hs⟩ := hsmall ρ hρ
  refine ⟨ρ, min δ ρ, hρ, lt_min hδ hρ, ?_⟩
  intro v hv hwa hmb
  by_contra! h
  have hx (x : α) (hmem : x ∈ v) : w x < min δ ρ := by
    by_contra! h'
    have hle := weight_le_sum hw hmem
    have hlt := (abs_lt.mp hwa).2
    have hgt := h x hmem h'
    linarith
  have hwε := abs_sum_bound (f := w) (ρ := ρ) v (fun x hmem => by
    rw [abs_of_pos (hw x)]
    exact (lt_min_iff.mp (hx x hmem)).2.le)
  have hmε := abs_sum_bound (f := m) (ρ := ρ) v
    (fun x hmem => (hs x (lt_min_iff.mp (hx x hmem)).1).le)
  have hlen := mul_le_mul_of_nonneg_right
    (show (v.length : ℝ) ≤ n by exact_mod_cast hv) hρ.le
  rw [abs_sub_comm] at hwa hmb
  have ha := abs_sub_abs_le_abs_sub a (v.map w).sum
  have hb := abs_sub_abs_le_abs_sub b (v.map m).sum
  linarith

/-- Bounded-length sums sufficiently close to a given pair contain an
exact representation of that pair after deleting some terms. -/
theorem exact_part_of_close (hw : ∀ x, 0 < w x)
    (hfin : ∀ a b : ℝ, 0 < a → {x | a ≤ w x ∧ w x ≤ b}.Finite)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, w x < δ → |m x| < ε)
    (n : ℕ) (a b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : List α, v.length ≤ n →
      |(v.map w).sum - a| < δ → |(v.map m).sum - b| < δ →
      ∃ p r : List α, v.Perm (p ++ r) ∧ (p.map w).sum = a ∧ (p.map m).sum = b := by
  induction n using Nat.strong_induction_on generalizing a b
  rename_i n ih
  by_cases hab : 0 < |a| + |b|
  · obtain ⟨ρ, η, hρ, hη, big⟩ := substantial_term hw hsmall n hab
    rcases n with _ | n
    · refine ⟨ρ, hρ, ?_⟩
      intro v hv hwv hmv
      obtain ⟨x, hx, _⟩ := big v hv hwv hmv
      have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hv)
      simp [hnil] at hx
    · choose ε hε hpart using (fun x => ih n (Nat.lt_succ_self n) (a - w x) (b - m x))
      obtain ⟨δ, hδ, hmin⟩ := uniform_pos (hfin η (a + ρ) hη) ε hε
      refine ⟨min ρ δ, lt_min hρ hδ, ?_⟩
      intro v hv hwv hmv
      obtain ⟨x, hx, hxb⟩ := big v hv (lt_min_iff.mp hwv).1 (lt_min_iff.mp hmv).1
      have hxε := hmin x hxb
      obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp hx
      have hp : (s ++ x :: t).Perm (x :: (s ++ t)) := List.perm_middle
      have hlen : (s ++ t).length ≤ n := by
        rw [hp.length_eq, List.length_cons] at hv
        omega
      rw [(hp.map w).sum_eq, List.map_cons, List.sum_cons] at hwv
      rw [(hp.map m).sum_eq, List.map_cons, List.sum_cons] at hmv
      have hw' : |((s ++ t).map w).sum - (a - w x)| < ε x := by
        rw [show ((s ++ t).map w).sum - (a - w x) =
            w x + ((s ++ t).map w).sum - a by ring]
        exact lt_of_lt_of_le (lt_min_iff.mp hwv).2 hxε
      have hm' : |((s ++ t).map m).sum - (b - m x)| < ε x := by
        rw [show ((s ++ t).map m).sum - (b - m x) =
            m x + ((s ++ t).map m).sum - b by ring]
        exact lt_of_lt_of_le (lt_min_iff.mp hmv).2 hxε
      obtain ⟨p, r, hpr, hpw, hpm⟩ := hpart x (s ++ t) hlen hw' hm'
      refine ⟨x :: p, r, hp.trans (hpr.cons x), ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, hpw]
        ring
      · rw [List.map_cons, List.sum_cons, hpm]
        ring
  · have ha := abs_eq_zero.mp (show |a| = 0 by linarith [abs_nonneg a, abs_nonneg b])
    have hb := abs_eq_zero.mp (show |b| = 0 by linarith [abs_nonneg a, abs_nonneg b])
    exact ⟨1, zero_lt_one, fun v _ _ _ => ⟨[], v, List.Perm.refl v, ha.symm, hb.symm⟩⟩

/-- The one-coordinate version needs no control of the second coordinate. -/
theorem exact_weight_part_of_close (hw : ∀ x, 0 < w x)
    (hfin : ∀ a b : ℝ, 0 < a → {x | a ≤ w x ∧ w x ≤ b}.Finite)
    (n : ℕ) (a : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : List α, v.length ≤ n →
      |(v.map w).sum - a| < δ →
      ∃ p r : List α, v.Perm (p ++ r) ∧ (p.map w).sum = a := by
  obtain ⟨δ, hδ, he⟩ := exact_part_of_close (m := fun _ => 0) hw hfin
    (fun ε hε => ⟨1, zero_lt_one, fun _ _ => by simpa using hε⟩) n a 0
  refine ⟨δ, hδ, fun v hv hwv => ?_⟩
  obtain ⟨p, r, hpr, hw', _⟩ := he v hv hwv
    (by simpa [List.map_const', List.sum_replicate] using hδ)
  exact ⟨p, r, hpr, hw'⟩

end Extraction

section Selection
variable {ι : Type} {w m : ι × ℤ → ℝ}

/-- After extracting the previous target there is precisely one term left. -/
private theorem Rigid.remainder {t v p r : List (ι × ℤ)} {x : ι × ℤ}
    (ht : Rigid w m t) (hx : 0 < w x) (hv : v.length ≤ (x :: t).length)
    (hvw : (v.map w).sum = ((x :: t).map w).sum) (hpr : v.Perm (p ++ r))
    (hpw : (p.map w).sum = (t.map w).sum) :
    p.length = t.length ∧ r.length = 1 ∧ (r.map w).sum = w x := by
  rw [(hpr.map w).sum_eq, List.map_append, List.sum_append, hpw,
    List.map_cons, List.sum_cons, add_comm (w x)] at hvw
  have hr := add_left_cancel hvw
  have hrpos : 0 < r.length := by
    by_contra! h
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    simp [he] at hr
    linarith
  rw [hpr.length_eq, List.length_append, List.length_cons] at hv
  have hp := ht.full p (by omega) hpw
  exact ⟨hp, by omega, hr⟩

/-- Append a single sufficiently small weight to any selected word.
The threshold is uniform across the choices of the new variable. -/
theorem Rigid.cons_small {t : List (ι × ℤ)} (ht : Rigid w m t)
    (hw : ∀ x, 0 < w x)
    (hfin : ∀ a b : ℝ, 0 < a → {x | a ≤ w x ∧ w x ≤ b}.Finite)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, w x < δ → |m x| < ε)
    (hinj : Function.Injective (fun x => (w x, m x))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ι × ℤ, w x < δ → Rigid w m (x :: t) := by
  obtain ⟨ρ, hρ, hwt⟩ := exact_weight_part_of_close hw hfin (t.length + 1) (t.map w).sum
  obtain ⟨η, hη, hpair⟩ :=
    exact_part_of_close hw hfin hsmall (t.length + 1) (t.map w).sum (t.map m).sum
  obtain ⟨δ, hδ, hcorr⟩ := hsmall η hη
  refine ⟨min ρ (min η δ), lt_min hρ (lt_min hη hδ), ?_⟩
  intro x hx
  obtain ⟨hxρ, hxηδ⟩ := lt_min_iff.mp hx
  obtain ⟨hxη, hxδ⟩ := lt_min_iff.mp hxηδ
  constructor
  · intro v hv hvw
    have hw' : |(v.map w).sum - (t.map w).sum| < ρ := by
      rwa [hvw, List.map_cons, List.sum_cons, add_sub_cancel_right, abs_of_pos (hw x)]
    obtain ⟨p, r, hpr, hpw⟩ := hwt v hv hw'
    obtain ⟨hp, hr, _⟩ := ht.remainder (hw x) hv hvw hpr hpw
    rw [hpr.length_eq, List.length_append, hp, hr, List.length_cons]
  · intro v hv hvw hvm
    have hw' : |(v.map w).sum - (t.map w).sum| < η := by
      rwa [hvw, List.map_cons, List.sum_cons, add_sub_cancel_right, abs_of_pos (hw x)]
    have hm' : |(v.map m).sum - (t.map m).sum| < η := by
      rw [hvm, List.map_cons, List.sum_cons, add_sub_cancel_right]
      exact hcorr x hxδ
    obtain ⟨p, r, hpr, hpw, hpm⟩ := hpair v hv hw' hm'
    obtain ⟨hp, hr, hrw⟩ := ht.remainder (hw x) hv hvw hpr hpw
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hr
    rw [(hpr.map m).sum_eq, List.map_append, List.sum_append, hpm, List.map_cons,
      List.sum_cons, List.map_cons, List.sum_cons, add_comm (m x)] at hvm
    have hym := add_left_cancel hvm
    have hy : y = x := hinj (Prod.ext (by simpa using hrw) (by simpa using hym))
    subst y
    exact hpr.trans (List.perm_append_comm.trans ((ht.unique p hp.le hpw hpm).cons x))

/-- Select integer displacements for any list of variables, with multiplicities.
Every competing representation using at most the chosen number of terms
is forced to use them all. If its second sum agrees too, it is a permutation. -/
theorem exists_rigid (hw : ∀ x, 0 < w x)
    (hfin : ∀ a b : ℝ, 0 < a → {x | a ≤ w x ∧ w x ≤ b}.Finite)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, w x < δ → |m x| < ε)
    (harb : ∀ i : ι, ∀ ε : ℝ, 0 < ε → ∃ k : ℤ, w (i,k) < ε)
    (hinj : Function.Injective (fun x => (w x, m x))) (t : List ι) :
    ∃ s : List (ι × ℤ), s.map Prod.fst = t ∧ Rigid w m s := by
  induction t with
  | nil =>
    refine ⟨[], rfl, ?_, ?_⟩
    · intro v hv _
      exact Nat.eq_zero_of_le_zero hv
    · intro v hv _ _
      rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hv)]
  | cons i t ih =>
    obtain ⟨s, hs, hr⟩ := ih
    obtain ⟨δ, hδ, hcons⟩ := hr.cons_small hw hfin hsmall hinj
    obtain ⟨k, hk⟩ := harb i δ hδ
    exact ⟨(i,k) :: s, by simp [hs], hcons _ hk⟩

end Selection

end PolySeam
