module
public import Expand
public import Gap
public import Window

@[expose] public section


/-!
# A finite lower bound at the marked exponent
The finite polynomial is expanded into words. All words landing at
the target have the same sign, and the explicit marked word occurs.
-/
open Filter Topology Finset
noncomputable section
namespace Seam
def Clear (s : Finset (ℕ × ℕ)) (t : ℕ × ℕ) (N g : ℕ) : Prop :=
  ∀ r ∈ s, ∀ w : Word N r,
    (expo w = target N t ∧ r = t ∧ (∀ i, 0 < (w.1 i).val) ∧ (∀ i, 0 < (w.2 i).val)) ∨
    expo w + g ≤ target N t ∨ target N t + g ≤ expo w

theorem clearance (s : Finset (ℕ × ℕ)) (t : ℕ × ℕ) (ht : ∀ r ∈ s, Before r t)
    (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ N : ℕ in atTop, ∀ H : ℕ,
      (H:ℝ) ≤ δ * (scale N:ℝ) → Clear s t N (cost s.card d 1 N + H) := by
  classical
  have hw (r : ↥s) := window r.val t (ht _ r.property)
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
  filter_upwards [cost_small s.card d 1 δ hδ, Filter.eventually_all.mpr hwin] with N hc hwN
  intro H hH r hr w
  let i : ↥s := ⟨r,hr⟩
  rcases hwN i w with h | h
  · exact Or.inl h
  right
  have hb : δ ≤ ε i / 2 := min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
  have hgap : ((cost s.card d 1 N + H:ℕ):ℝ) ≤ |(expo w : ℝ) - (target N t : ℝ)| := by
    apply le_trans _ h
    push_cast
    linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (scale N))]
  rcases le_total (expo w) (target N t) with hu | hu
  · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hu))] at hgap
    left
    exact_mod_cast (show (expo w : ℝ) + ↑(cost s.card d 1 N + H : ℕ) ≤ ↑(target N t) by linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hu))] at hgap
    right
    exact_mod_cast (show (target N t : ℝ) + ↑(cost s.card d 1 N + H : ℕ) ≤ ↑(expo w) by linarith)

theorem witness_word (t : ℕ × ℕ) (N : ℕ) (hN : degree t + 1 ≤ N) :
    ∃ w : Word N t, expo w = target N t ∧
      (∀ i, 0 < (w.1 i).val) ∧ (∀ i, 0 < (w.2 i).val) := by
  unfold degree at hN
  refine ⟨(fun i => ⟨N+i.val, by omega⟩, fun i => ⟨2*(N+i.val)+1, by omega⟩),
    rfl, fun i => ?_, fun i => ?_⟩ <;> dsimp <;> omega

theorem partial_lower (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ → ℤ) (t : ℕ × ℕ)
    (ht : t ∈ s) (hp : 0 < p t * (-1 : ℤ)^degree t) (N d H : ℕ)
    (hN : degree t + 1 ≤ N) (hd : ∀ r ∈ s, degree r ≤ d)
    (hH : ∀ r ∈ s, (p r).natAbs ≤ 10^H)
    (sep : Clear s t N (cost s.card d 1 N + H)) :
    1 / (2 * ((rowDen N ^ d : ℕ):ℝ) * 10^(target N t)) ≤ |partialValue s p N| := by
  classical
  let g := cost s.card d 1 N + H
  have hg : 0 < g := by unfold g cost; omega
  let q := rowDen N ^ d
  have hq : 0 < q := pow_pos (common_pos _) _
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let B := 10^H * 100^d * q
  let e (i : Words s N) := expo i.2
  have cert (i : Words s N) : ∃ z : ℤ, (z:ℝ) = factor p i.2 * (q:ℝ) := by
    simpa only [q, Nat.cast_pow] using factor_den p i.2 (hd _ i.1.property)
  choose a ha using cert
  have hb (i : Words s N) : (a i).natAbs ≤ B := by
    have h : |(a i : ℝ)| ≤ (B:ℝ) := by
      rw [ha, abs_mul, abs_of_pos hq']
      unfold B
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow 100, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right
        (factor_bound p i.2 (hH _ i.1.property) (hd _ i.1.property)) hq'.le
    apply Nat.cast_le (α := ℝ) |>.mp
    simpa using h
  have hgap (i : Words s N) :
      e i = target N t ∨ e i + g ≤ target N t ∨ target N t + g ≤ e i := by
    rcases sep _ i.1.property i.2 with h | h
    · exact .inl h.1
    · exact .inr h
  have hpos (i : Words s N) (hi : e i = target N t) : 0 < a i := by
    rcases sep _ i.1.property i.2 with ⟨_,h,hu,hv⟩ | h
    · have ht' : 0 < p i.1.val * (-1:ℤ)^degree i.1.val := by rw [h]; exact hp
      have : (0:ℝ) < a i := by
        rw [ha]
        exact mul_pos (factor_pos p i.2 ht' hu hv) hq'
      exact_mod_cast this
    · change expo i.2 = target N t at hi
      unfold g at hg
      omega
  obtain ⟨w, hw, _, _⟩ := witness_word t N hN
  let i : Words s N := ⟨⟨t,ht⟩,w⟩
  have hc : 4 * Fintype.card (Words s N) * B < 10^g := by
    unfold g
    rw [pow_add]
    convert Nat.mul_lt_mul_of_pos_right (cost_ok s N d 1 hd) (by positivity : 0 < (10:ℕ)^H) using 1
    unfold B q
    ring
  have hh := finite_gap a e q B (target N t) g hq hg hb hgap (fun j hj => (hpos j hj).le)
    ⟨i,hw,hpos i hw⟩ hc
  rw [expansion]
  convert hh using 2
  congr 1
  funext j
  rw [ha]
  dsimp only [e]
  field_simp
end Seam
