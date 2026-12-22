module
public import Mathlib
public import Core
public import SignedPair

@[expose] public section


/-!
# Relative positions in a moving decimal window

A free ultrafilter fixes a subsequence-independent choice of the finitely many
coordinates. A bounded normalized length either disappears or comes from
one fixed integer shift. The list construction keeps track of the missing
coordinates and the even-width square terms.
-/
open Filter Topology Finset DigitalSeam
noncomputable section
namespace Seam.Window

abbrev U := (hyperfilter ℕ).toFilter

def shift (n : ℕ) (j : ℤ) := ((n : ℤ) + j).toNat

theorem one_slot (N h f : ℕ → ℕ) (hN : Tendsto N U atTop) (hf : Monotone f)
    (c K : ℝ) (hc : 0 < c)
    (hlim : ∀ j : ℤ, Tendsto (fun n => (f (shift n j) : ℝ) / scale n)
      atTop (𝓝 (c * (10 : ℝ)^j)))
    (hbd : ∀ᶠ k in U, (f (h k) : ℝ) / scale (N k) ≤ K) :
    Tendsto (fun k => (f (h k) : ℝ) / scale (N k)) U (𝓝 0) ∨
      ∃ j : ℤ, Tendsto (fun k => (f (h k) : ℝ) / scale (N k)) U (𝓝 (c * (10 : ℝ)^j)) ∧
        ∀ᶠ k in U, h k = shift (N k) j := by
  by_cases lo : ∃ t : ℤ, ∀ᶠ k in U, t ≤ (h k : ℤ) - N k
  · right
    obtain ⟨t, ht⟩ := lo
    have hg : Tendsto (fun n : ℕ => c * (10 : ℝ)^n) atTop atTop :=
      Tendsto.const_mul_atTop hc (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    obtain ⟨z, hz⟩ := (hg.eventually (eventually_gt_atTop K)).exists
    have hz' : K < c * (10 : ℝ)^(z : ℤ) := by simpa using hz
    have hb := ((hlim z).comp hN).eventually_const_lt hz'
    have hI : ∀ᶠ k in U, ∃ i ∈ Set.Icc t (z : ℤ), (h k : ℤ) - N k = i := by
      filter_upwards [ht, hb, hbd] with k ht' hb' hk
      refine ⟨_, ⟨ht', ?_⟩, rfl⟩
      by_contra! hn
      have hh : shift (N k) z ≤ h k := by unfold shift; omega
      have hl : (f (shift (N k) z) : ℝ) / scale (N k) ≤ (f (h k) : ℝ) / scale (N k) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hf hh) (by positivity)
      exact (not_lt_of_ge (hl.trans hk)) hb'
    obtain ⟨j, _, hj⟩ := (Ultrafilter.eventually_exists_mem_iff
      (Set.finite_Icc t (z : ℤ))).mp hI
    have he : ∀ᶠ k in U, h k = shift (N k) j := by
      filter_upwards [hj] with k hk
      unfold shift
      omega
    refine ⟨j, ((hlim j).comp hN).congr' ?_, he⟩
    filter_upwards [he] with k hk
    simp only [Function.comp_apply, hk]
  · left
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      exact Eventually.of_forall fun _ => ha.trans_le (by positivity)
    intro b hb
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 10⁻¹) (by norm_num)).const_mul c
    rw [mul_zero] at hpow
    obtain ⟨z, hz⟩ := (hpow.eventually_lt_const hb).exists
    have hz' : c * (10 : ℝ)^(-(z:ℤ)) < b := by simpa [zpow_neg] using hz
    have hsmall := ((hlim (-(z:ℤ))).comp hN).eventually_lt_const hz'
    have hh : ∀ᶠ k in U, ¬ (-(z:ℤ) ≤ (h k : ℤ) - N k) :=
      Ultrafilter.eventually_not.mpr (fun hn => lo ⟨_, hn⟩)
    filter_upwards [hh, hsmall] with k hk hs
    have hle : h k ≤ shift (N k) (-(z:ℤ)) := by unfold shift; omega
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (by exact_mod_cast hf hle) (by positivity)) hs


def coeff (m : ℕ) : ℝ := if m = 0 then 1 else 2 * Real.sqrt 10

def idx (m n : ℕ) (j : ℤ) := (m+1) * shift n j + m

def slot (m : ℕ) (N h : ℕ → ℕ) : Prop :=
    Tendsto (fun k => (len m (h k) : ℝ) / scale (N k)) U (𝓝 0) ∨
    (m = 1 ∧ ∃ j : ℤ, Tendsto (fun k => (len m (h k) : ℝ) / scale (N k))
      U (𝓝 (2 * (10 : ℝ)^j))) ∨
    ∃ j : ℤ, Tendsto (fun k => (len m (h k) : ℝ) / scale (N k))
      U (𝓝 (coeff m * (10 : ℝ)^j)) ∧
      ∀ᶠ k in U, h k = idx m (N k) j

def total {d : ℕ} (m : ℕ) (h : Fin d → ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i, len m (h i k)

def readList (m n : ℕ) (A : List ℤ) : ℕ :=
  (A.map (fun j => len m (idx m n j))).sum

private theorem total_cons {d : ℕ} (m : ℕ) (h : Fin (d+1) → ℕ → ℕ) (k : ℕ) :
    total m h k = len m (h 0 k) + total m (fun i : Fin d => h i.succ) k := by
  unfold total
  rw [Fin.sum_univ_succ]

private theorem total_limit {d : ℕ} (m : ℕ) (h : Fin (d+1) → ℕ → ℕ)
    (N : ℕ → ℕ) {x y : ℝ}
    (h0 : Tendsto (fun k => (len m (h 0 k) : ℝ) / scale (N k)) U (𝓝 x))
    (h1 : Tendsto (fun k => (total m (fun i : Fin d => h i.succ) k : ℝ) /
      scale (N k)) U (𝓝 y)) :
    Tendsto (fun k => (total m h k : ℝ) / scale (N k)) U (𝓝 (x+y)) := by
  apply (h0.add h1).congr'
  exact Eventually.of_forall fun k => by simp only [total_cons, Nat.cast_add, add_div]

theorem collect (N : ℕ → ℕ) (hN : Tendsto N U atTop) (m d : ℕ)
    (h : Fin d → ℕ → ℕ) (hs : ∀ i, slot m N (h i)) :
    ∃ (A E : List ℤ) (I : ℕ),
    A.length + E.length + I = d ∧ (m = 0 → E = []) ∧
    Tendsto (fun k => (total m h k : ℝ) / scale (N k))
      U (𝓝 (coeff m * zweight A + 2 * zweight E)) ∧
    (E = [] → I = 0 → ∀ᶠ k in U,
      total m h k = readList m (N k) A ∧ ∀ i, 0 < h i k) := by
  induction d with
  | zero =>
    refine ⟨[], [], 0, rfl, fun _ => rfl, ?_, ?_⟩
    · simp [total, zweight]
    · simp [total, readList]
  | succ d ih =>
    obtain ⟨A, E, I, hl, hm, ht, he⟩ :=
      ih (fun i => h i.succ) (fun i => hs i.succ)
    rcases hs 0 with hz | ⟨hm', j, hj⟩ | ⟨j, hj, hj'⟩
    · refine ⟨A, E, I+1, by omega, hm, ?_, by simp⟩
      simpa only [zero_add] using total_limit m h N hz ht
    · refine ⟨A, j :: E, I, ?_, by omega, ?_, by simp⟩
      · simp only [List.length_cons]
        omega
      have hx := total_limit m h N hj ht
      rw [show coeff m * zweight A + 2 * zweight (j :: E) =
          2 * (10:ℝ)^j + (coeff m * zweight A + 2 * zweight E) by
        simp only [zweight, List.map_cons, List.sum_cons]
        ring]
      exact hx
    · refine ⟨j :: A, E, I, ?_, hm, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · have hx := total_limit m h N hj ht
        rw [show coeff m * zweight (j :: A) + 2 * zweight E =
            coeff m * (10:ℝ)^j + (coeff m * zweight A + 2 * zweight E) by
          simp only [zweight, List.map_cons, List.sum_cons]
          ring]
        exact hx
      · intro hE hI
        filter_upwards [he hE hI, hj', hN.eventually (eventually_gt_atTop (-j).toNat)]
          with k hk hk' hk''
        constructor
        · rw [total_cons, hk', hk.1]
          simp only [readList, List.map_cons, List.sum_cons]
        · intro i
          refine Fin.cases ?_ (fun i => hk.2 i) i
          rw [hk']
          have hpos : 0 < shift (N k) j := by unfold shift; omega
          unfold idx
          positivity

private lemma range_ofFn (v : ℕ) :
    List.range v = List.ofFn (fun i : Fin v => i.val) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [List.range_succ_eq_map, List.ofFn_succ, ih, List.map_ofFn]
    rfl

theorem read_marks (n m v : ℕ) :
    readList m n (marks 0 v) = ∑ i : Fin v, len m ((m+1)*(n+i.val) + m) := by
  simp only [readList, marks, range_ofFn, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, idx, shift, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [show ((n : ℤ) + (i.val : ℤ)).toNat = n + i.val by omega]

theorem marks_sum (v : ℕ) :
    zweight (marks 0 v) = ∑ i : Fin v, (10 : ℝ)^i.val := by
  simp [zweight, marks, range_ofFn, List.map_ofFn, List.sum_ofFn]

theorem read_perm {A B : List ℤ} (n m : ℕ) (hp : A.Perm B) :
    readList m n A = readList m n B :=
  (hp.map (fun j => len m (idx m n j))).sum_eq

theorem scale_pos : ∀ᶠ n in atTop, 0 < (scale n : ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold scale
  positivity

end Seam.Window
