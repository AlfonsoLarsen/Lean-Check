module
public import Mathlib
public import WindowCore
public import Limits

@[expose] public section


/-!
# Uniform separation from the marked exponent

Any counterexample sequence forces a matching limit of normalized
lengths. Exact separation of the two real axes and of the signed exponent
lists then shows that the match is an actual permutation for all indices
in a set belonging to the free ultrafilter. That contradicts the choice
of the sequence.
-/
open Filter Topology Finset DigitalSeam
noncomputable section
namespace Seam
namespace Window

private lemma slot_zero (N h : ℕ → ℕ) (hN : Tendsto N U atTop) (K : ℝ)
    (hbd : ∀ᶠ k in U, (len 0 (h k) : ℝ) / scale (N k) ≤ K) : slot 0 N h := by
  rcases one_slot N h (len 0) hN (len_strict 0 (by decide)).monotone 1 K
    (by norm_num) (fun j => by rw [one_mul]; exact len0_lim_z j) hbd with
    hz | ⟨j, hj, he⟩
  · exact .inl hz
  · exact .inr (.inr ⟨j, hj, by simpa [idx] using he⟩)

private lemma slot_one (N h : ℕ → ℕ) (hN : Tendsto N U atTop) (K : ℝ)
    (hbd : ∀ᶠ k in U, (len 1 (h k) : ℝ) / scale (N k) ≤ K) : slot 1 N h := by
  let d := fun k => h k / 2
  have hpar : (∀ᶠ k in U, h k = 2 * d k) ∨ (∀ᶠ k in U, h k = 2 * d k + 1) := by
    apply Ultrafilter.eventually_or.mp
    exact Eventually.of_forall fun k => by dsimp [d]; omega
  rcases hpar with he | ho
  · have hb : ∀ᶠ k in U, (len 1 (2*d k) : ℝ) / scale (N k) ≤ K := by
      filter_upwards [he, hbd] with k hk hb
      rwa [← hk]
    have hc : (fun k => (len 1 (2*d k) : ℝ) / scale (N k)) =ᶠ[U]
        (fun k => (len 1 (h k) : ℝ) / scale (N k)) := by
      filter_upwards [he] with k hk
      simp only [hk]
    rcases one_slot N d (fun n => len 1 (2*n)) hN
      (fun i j hij => (len_strict 1 (by decide)).monotone (by omega))
      2 K (by norm_num) len1even_lim_z hb with hz | ⟨j,hj,_⟩
    · exact .inl (hz.congr' hc)
    · exact .inr (.inl ⟨rfl, j, hj.congr' hc⟩)
  · have hb : ∀ᶠ k in U, (len 1 (2*d k+1) : ℝ) / scale (N k) ≤ K := by
      filter_upwards [ho, hbd] with k hk hb
      rwa [← hk]
    have hc : (fun k => (len 1 (2*d k+1) : ℝ) / scale (N k)) =ᶠ[U]
        (fun k => (len 1 (h k) : ℝ) / scale (N k)) := by
      filter_upwards [ho] with k hk
      simp only [hk]
    rcases one_slot N d (fun n => len 1 (2*n+1)) hN
      (fun i j hij => (len_strict 1 (by decide)).monotone (by omega))
      (2 * Real.sqrt 10) K (by positivity) len1odd_lim_z hb with hz | ⟨j,hj,hj'⟩
    · exact .inl (hz.congr' hc)
    · refine .inr (.inr ⟨j, hj.congr' hc, ?_⟩)
      filter_upwards [ho, hj'] with k hk hkj
      rw [hk, hkj]
      rfl

private def value (t : ℕ × ℕ) : ℝ :=
  zweight (marks 0 t.1) + 2 * Real.sqrt 10 * zweight (marks 0 t.2)

private theorem target_value (t : ℕ × ℕ) :
    Tendsto (fun n => (target n t : ℝ) / scale n) atTop (𝓝 (value t)) := by
  simp only [value, marks_sum, Finset.mul_sum]
  exact target_lim t

private theorem uniform_match (p t : ℕ × ℕ) (hp : Before p t)
    (N : ℕ → ℕ) (hN : Tendsto N U atTop) (w : ∀ k, Word (N k) p)
    (hw : Tendsto (fun k => (expo (w k) : ℝ) / scale (N k)) U (𝓝 (value t))) :
    ∀ᶠ k in U, expo (w k) = target (N k) t ∧ p = t ∧
        (∀ i, 0 < ((w k).1 i).val) ∧ (∀ i, 0 < ((w k).2 i).val) := by
  let f := fun i k => ((w k).1 i).val
  let g := fun i k => ((w k).2 i).val
  have hbd := hw.eventually_lt_const (lt_add_one (value t))
  have hf : ∀ i, slot 0 N (f i) := by
    intro i
    apply slot_zero N (f i) hN (value t + 1)
    filter_upwards [hbd] with k hk
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hk.le
    have hh : len 0 (f i k) ≤ expo (w k) := by
      unfold expo
      exact le_trans (Finset.single_le_sum (f := fun i => len 0 (f i k))
        (fun _ _ => Nat.zero_le _) (mem_univ i)) (Nat.le_add_right _ _)
    exact_mod_cast hh
  have hg : ∀ i, slot 1 N (g i) := by
    intro i
    apply slot_one N (g i) hN (value t + 1)
    filter_upwards [hbd] with k hk
    refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) hk.le
    have hh : len 1 (g i k) ≤ expo (w k) := by
      unfold expo
      exact le_trans (Finset.single_le_sum (f := fun i => len 1 (g i k))
        (fun _ _ => Nat.zero_le _) (mem_univ i)) (Nat.le_add_left _ _)
    exact_mod_cast hh
  obtain ⟨A, E', I, ha, he', hA, h0⟩ := collect N hN 0 p.1 f hf
  obtain ⟨B, E, J, hb, _, hB, h1⟩ := collect N hN 1 p.2 g hg
  specialize he' rfl
  subst E'
  simp only [List.length_nil, add_zero] at ha
  have hlex : Prod.Lex (· < ·) (· ≤ ·)
      (B.length + E.length + J, A.length + I) (t.2, t.1) := by
    rw [hb, ha]
    exact hp
  have hlim : Tendsto (fun k => (expo (w k) : ℝ) / scale (N k))
      U (𝓝 (coeff 0 * zweight A + 2 * zweight [] +
        (coeff 1 * zweight B + 2 * zweight E))) := by
    apply (hA.add hB).congr'
    exact Eventually.of_forall fun k => by simp only [expo, total, Nat.cast_add, add_div, f, g]
  have heq : zweight A + 2 * zweight E + 2 * Real.sqrt 10 * zweight B = value t := by
    rw [← tendsto_nhds_unique hlim hw]
    simp [coeff, zweight]
    ring
  obtain ⟨hpB, hpA, hE, hI, hJ⟩ :=
    signed_pair_isolation A B E 0 t.2 t.1 I J hlex heq
  have peq : p = t := by
    have ha' := hpA.length_eq
    have hb' := hpB.length_eq
    simp only [marks, List.length_map, List.length_range] at ha' hb'
    rw [hE, List.length_nil] at hb
    exact Prod.ext (by omega) (by omega)
  filter_upwards [h0 rfl hI, h1 hE hJ] with k hk hl
  refine ⟨?_, peq, hk.2, hl.2⟩
  change total 0 f k + total 1 g k = _
  rw [hk.1, hl.1, read_perm _ _ hpA, read_perm _ _ hpB, read_marks, read_marks]
  simp [target]

end Window

open Window

/-- A uniform gap outside the exact marked words. -/
theorem window (p t : ℕ × ℕ) (hp : Before p t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop, ∀ w : Word N p,
      (expo w = target N t ∧ p = t ∧ (∀ i, 0 < (w.1 i).val) ∧ (∀ i, 0 < (w.2 i).val)) ∨
      ε * (scale N : ℝ) ≤ |(expo w : ℝ) - (target N t : ℝ)| := by
  by_contra h
  have bad : ∀ k : ℕ, ∃ N : ℕ, k ≤ N ∧ ∃ w : Word N p,
      ¬ (expo w = target N t ∧ p = t ∧ (∀ i, 0 < (w.1 i).val) ∧ (∀ i, 0 < (w.2 i).val)) ∧
      |(expo w : ℝ) - (target N t : ℝ)| < (1 / ((k:ℝ) + 1)) * scale N := by
    intro k
    by_contra he
    refine h ⟨1 / ((k:ℝ) + 1), by positivity, eventually_atTop.mpr ⟨k, ?_⟩⟩
    intro N hn w
    by_contra hnw
    exact he ⟨N, hn, w, fun h' => hnw (.inl h'), lt_of_not_ge fun h' => hnw (.inr h')⟩
  choose N hn w hbad hsmall using bad
  have hN : Tendsto N U atTop :=
    (tendsto_atTop_mono hn tendsto_id).mono_left Nat.hyperfilter_le_atTop
  have hzero : Tendsto (fun k => (expo (w k) : ℝ) / scale (N k) -
      (target (N k) t : ℝ) / scale (N k)) U (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr ?_
    have hlim : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + 1)) U (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [hN.eventually Window.scale_pos] with k hpos
    simp only [Function.comp_apply, ← sub_div, abs_div, abs_of_pos hpos]
    exact (div_le_iff₀ hpos).mpr (hsmall k).le
  have he : Tendsto (fun k => (expo (w k) : ℝ) / scale (N k)) U (𝓝 (value t)) := by
    simpa only [Function.comp_def, zero_add, sub_add_cancel]
      using hzero.add ((target_value t).comp hN)
  obtain ⟨k, hk⟩ := (uniform_match p t hp N hN w he).exists
  exact hbad k hk

end Seam

#print axioms Seam.window
