module
public import Window
public import Budget
public import Gap

@[expose] public section

/-! # Isolating a marked coefficient in a rational truncation -/

open Filter Topology Finset
open Seam (scale finite_gap)
noncomputable section
namespace PowerSeam

def Clear (S : Finset ℕ) (s : Finset (ℕ → ℕ)) (t : ℕ → ℕ) (c N g : ℕ) : Prop :=
  ∀ r ∈ s, ∀ w : Word S c N r,
    (expo w = target S N t ∧ (∀ n ∈ S, r n = t n) ∧ (∀ n i, 0 < (w n i).val)) ∨
    expo w + g ≤ target S N t ∨ target S N t + g ≤ expo w

theorem clearance (S : Finset ℕ) (hs : ∀ n ∈ S, 0 < n)
    (s : Finset (ℕ → ℕ)) (t : ℕ → ℕ) (ht : ∀ r ∈ s, DescLex S r t)
    (c B d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ N : ℕ in atTop, ∀ H : ℕ,
      (H:ℝ) ≤ δ * (scale N:ℝ) → Clear S s t c N (cost s.card c B d N + H) := by
  classical
  have hw (r : ↥s) := window S hs c r.val t (ht _ r.property)
  choose ε hε hwin using hw
  let T : Finset ℝ := insert 1 (univ.image (fun i => ε i / 2))
  let δ := T.min' ⟨1, mem_insert_self ..⟩
  have hδ : 0 < δ := by
    have hh : δ ∈ T := min'_mem T _
    rcases mem_insert.mp hh with he | hi
    · exact he.symm ▸ (by norm_num : (0:ℝ)<1)
    obtain ⟨i,_,e⟩ := mem_image.mp hi
    rw [← e]
    exact half_pos (hε i)
  refine ⟨δ, hδ, min'_le _ _ (mem_insert_self ..), ?_⟩
  filter_upwards [cost_small s.card c B d δ hδ, Filter.eventually_all.mpr hwin] with N hc hwN
  intro H hH r hr w
  let i : ↥s := ⟨r,hr⟩
  rcases hwN i w with h | h
  · exact Or.inl h
  right
  have hb : δ ≤ ε i / 2 := min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
  have hgap : ((cost s.card c B d N + H:ℕ):ℝ) ≤ |(expo w : ℝ) - (target S N t : ℝ)| := by
    apply le_trans _ h
    push_cast
    linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (scale N))]
  rcases le_total (expo w) (target S N t) with hu | hu
  · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hu))] at hgap
    left
    exact_mod_cast (show (expo w : ℝ) + ↑(cost s.card c B d N + H : ℕ) ≤ ↑(target S N t) by linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hu))] at hgap
    right
    exact_mod_cast (show (target S N t : ℝ) + ↑(cost s.card c B d N + H : ℕ) ≤ ↑(expo w) by linarith)

theorem witness_word (S : Finset ℕ) (t : ℕ → ℕ) (c N : ℕ)
    (hc : ∀ n ∈ S, 2*(n+1) ≤ c) (hN : S.sup t + 1 ≤ N) :
    ∃ w : Word S c N t, expo w = target S N t := by
  have fit (n : ↥S) (i : Fin (t n.val)) : mark n.val N i.val < c*N+1 := by
    have ht : t n.val ≤ S.sup t := Finset.le_sup n.property
    have hi : i.val < t n.val := i.isLt
    have h1 := Nat.mul_le_mul_left n.val (by omega : N+i.val ≤ 2*N)
    have h2 := Nat.mul_le_mul_right N (hc n.val n.property)
    rw [show 2*(n.val+1)*N = n.val*(2*N)+2*N by ring] at h2
    unfold mark
    split <;> omega
  exact ⟨fun n i => ⟨_,fit n i⟩,rfl⟩

theorem partial_lower (S : Finset ℕ) (s : Finset (ℕ → ℕ)) (supp : Supported S s)
    (P : DataSet) (p : (ℕ → ℕ) → ℤ) (t : ℕ → ℕ)
    (ht : t ∈ s) (hp : 0 < p t * (-1 : ℤ)^degree S t) (c B N d H : ℕ)
    (hc : ∀ n ∈ S, 2*(n+1) ≤ c) (hB : 1 ≤ B)
    (hb : ∀ n ∈ S, ∀ h : ℕ, |coeff P n h| ≤ (B:ℝ))
    (hN : S.sup t + 1 ≤ N) (hd : ∀ r ∈ s, degree S r ≤ d)
    (hH : ∀ r ∈ s, (p r).natAbs ≤ 10^H)
    (sep : Clear S s t c N (cost s.card c B d N + H)) :
    1 / (2 * ((rowDen c N ^ d : ℕ):ℝ) * 10^(target S N t)) ≤
      |poly S s p (fun n => cut P n c N)| := by
  classical
  let g := cost s.card c B d N + H
  have hg : 0 < g := by unfold g cost; omega
  let q := rowDen c N ^ d
  have hq : 0 < q := pow_pos (common_pos _ _) _
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let A := 10^H * B^d * q
  let e (i : Words S s c N) := expo i.2
  have cert (i : Words S s c N) : ∃ z : ℤ, (z:ℝ) = factor P p i.2 * (q:ℝ) := by
    obtain ⟨z,hz⟩ := factor_den P p i.2 (rowDen c N) d (hd _ i.1.property)
      (fun n hn => den_coeff P n c N (by have := hc n hn; omega))
    refine ⟨z, ?_⟩
    rw [mul_comm, ← hz, show (q:ℝ) = (rowDen c N:ℝ)^d by simp [q]]
  choose a ha using cert
  have hbound (i : Words S s c N) : (a i).natAbs ≤ A := by
    have h : |(a i : ℝ)| ≤ (A:ℝ) := by
      rw [ha, abs_mul, abs_of_pos hq']
      unfold A
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow 10, Nat.cast_pow B, Nat.cast_ofNat]
      refine mul_le_mul_of_nonneg_right ((factor_bound P p i.2 B H (hH _ i.1.property) hb).trans ?_) hq'.le
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (show (1:ℝ) ≤ (B:ℝ) by exact_mod_cast hB) (hd _ i.1.property)) (by positivity)
    apply Nat.cast_le (α := ℝ) |>.mp
    simpa using h
  have hgap (i : Words S s c N) :
      e i = target S N t ∨ e i + g ≤ target S N t ∨ target S N t + g ≤ e i := by
    rcases sep _ i.1.property i.2 with h | h
    · exact .inl h.1
    · exact .inr h
  have hpos (i : Words S s c N) (hi : e i = target S N t) : 0 < a i := by
    rcases sep _ i.1.property i.2 with ⟨_,h,hu⟩ | h
    · have he : i.1.val = t := by
        funext n
        by_cases hn : n ∈ S
        · exact h n hn
        · rw [supp _ i.1.property n hn, supp _ ht n hn]
      have ht' : 0 < p i.1.val * (-1:ℤ)^degree S i.1.val := by rw [he]; exact hp
      have : (0:ℝ) < a i := by
        rw [ha]
        exact mul_pos (factor_pos P p i.2 ht' hu) hq'
      exact_mod_cast this
    · change expo i.2 = target S N t at hi
      unfold g at hg
      omega
  obtain ⟨w, hw⟩ := witness_word S t c N hc hN
  let i : Words S s c N := ⟨⟨t,ht⟩,w⟩
  have hcost : 4 * Fintype.card (Words S s c N) * A < 10^g := by
    unfold g
    rw [pow_add]
    convert Nat.mul_lt_mul_of_pos_right (cost_ok S s c B N d hd) (by positivity : 0 < (10:ℕ)^H) using 1
    unfold A q
    ring
  have hh := finite_gap a e q A (target S N t) g hq hg hbound hgap (fun j hj => (hpos j hj).le)
    ⟨i,hw,hpos i hw⟩ hcost
  rw [expansion]
  convert hh using 2
  congr 1
  funext j
  rw [ha]
  dsimp only [e]
  field_simp

end PowerSeam
end

#print axioms PowerSeam.clearance
#print axioms PowerSeam.partial_lower
