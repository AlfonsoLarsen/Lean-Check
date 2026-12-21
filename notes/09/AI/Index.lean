module

public import Star.GridStable
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! A lower bound for the extension degree from pairwise distinct initial orders. -/

@[expose] public section
open Kepler.Moving
namespace SeamAI

variable {K : Type} [Field K] {S : Subring K} {U : K} {d w : ℕ}

lemma index_initial_pow {y : K} (hy : Initial S U w y) (hu : U ∈ S) (n : ℕ) :
    Initial S U (w * n) (y ^ n) := by
  induction n with
  | zero =>
    refine ⟨1, S.one_mem, one_ne_zero, by simp, 0, S.zero_mem, ?_⟩
    simp
  | succ n ih =>
    rw [Nat.mul_succ, pow_succ]
    exact Seam.initial_shift' hy ih hu

lemma index_scaled_sum {ι : Type} (t : Finset ι) {f : ι → K} {n : ℕ}
    (h : ∀ i ∈ t, Scaled S U n (f i)) : Scaled S U n (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, S.zero_mem, by simp⟩
  | @insert a t ht ih =>
    obtain ⟨x,hx,hax⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨z,hz,htz⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨x+z, S.add_mem hx hz, ?_⟩
    rw [Finset.sum_insert ht, hax, htz, mul_add]

lemma index_sum_ne_zero {ι : Type} (t : Finset ι) (ht : t.Nonempty)
    (hU : U ≠ 0) (hu : U ∈ S) (htiny : ∀ v ∈ S, U*v ≠ -1)
    (f : ι → K) (n : ι → ℕ) (hn : Function.Injective n)
    (hi : ∀ i ∈ t, Initial S U (n i) (f i)) : ∑ i ∈ t, f i ≠ 0 := by
  classical
  obtain ⟨a,ha,hmin⟩ := t.exists_min_image n ht
  rw [← Finset.add_sum_erase t f ha]
  have hrest : Scaled S U (n a + 1) (∑ i ∈ t.erase a, f i) := by
    apply index_scaled_sum
    intro i hi'
    obtain ⟨hia,hit⟩ := Finset.mem_erase.mp hi'
    exact ((hi i hit).scaled hu).weaken hu
      (lt_of_le_of_ne (hmin i hit) (fun e => hia (hn e.symm)))
  exact Seam.initial_ne_zero ((hi a ha).add_higher hrest hu (Nat.lt_succ_self _)) hU htiny

/-- Every nonzero element of B has initial order divisible by d, after a shift
by a power of U of order divisible by d. Thus y of order prime to d contributes
at least d independent powers. -/
theorem index_linearIndependent
    (hU : U ≠ 0) (hu : U ∈ S) (htiny : ∀ v ∈ S, U*v ≠ -1)
    (hw : d.Coprime w) (_hd : 0 < d)
    (B : Subfield K) (hB : ∀ c ∈ B, c ≠ 0 → ∃ i j : ℕ, Initial S U (d*i) (U^(d*j)*c))
    (y : K) (hy : Initial S U w y) :
    LinearIndependent B (fun i : Fin d => y^i.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum a
  by_contra ha
  let t := Finset.univ.filter (fun i => c i ≠ 0)
  have ht : t.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  have hc (i : Fin d) : ∃ e j : ℕ, c i ≠ 0 →
      Initial S U (d * e) (U ^ (d * j) * (c i : K)) := by
    by_cases hci : c i = 0
    · exact ⟨0,0,fun h => (h hci).elim⟩
    obtain ⟨e,j,h⟩ := hB _ (c i).property (fun h => hci (Subtype.ext h))
    exact ⟨e,j,fun _ => h⟩
  choose e j hj using hc
  let J := Finset.univ.sup j
  let f := fun i : Fin d => U ^ (d * J) * (c i : K) * y ^ i.val
  let n := fun i : Fin d => d * (J - j i + e i) + w * i.val
  have hinj : Function.Injective n := by
    intro i k hik
    have hm : w * i.val ≡ w * k.val [MOD d] := by
      have he := congrArg (fun a => a % d) hik
      simpa [n, Nat.ModEq, Nat.add_mod] using he
    have he := Nat.ModEq.cancel_left_of_coprime hw hm
    exact Fin.ext (he.eq_of_lt_of_lt (by omega) (by omega))
  have hi (i : Fin d) (hit : i ∈ t) : Initial S U (n i) (f i) := by
    have hji : j i ≤ J := Finset.le_sup (Finset.mem_univ i)
    have he := (hj i (Finset.mem_filter.mp hit).2).shift
      S.one_mem (by simp) one_ne_zero (d * (J - j i))
    rw [mul_one, ← mul_assoc, ← pow_add, ← Nat.mul_add, ← Nat.mul_add,
        Nat.sub_add_cancel hji] at he
    exact Seam.initial_shift' (index_initial_pow hy hu i.val) he hu
  apply index_sum_ne_zero t ht hU hu htiny f n hinj hi
  have he : ∑ i ∈ t, f i = ∑ i, f i := by
    refine Finset.sum_filter_of_ne (fun i _ h => ?_)
    intro hz
    exact h (by simp [f, hz])
  rw [he]
  change ∑ i, (c i : K) * y ^ i.val = 0 at hsum
  simp only [f, mul_assoc, ← Finset.mul_sum, hsum, mul_zero]

/-- Every finite intermediate field containing y has degree at least d. -/
theorem index_finrank_le
    (hU : U ≠ 0) (hu : U ∈ S) (htiny : ∀ v ∈ S, U*v ≠ -1)
    (hw : d.Coprime w) (hd : 0 < d)
    (B : Subfield K) (hB : ∀ c ∈ B, c ≠ 0 → ∃ i j : ℕ, Initial S U (d*i) (U^(d*j)*c))
    (y : K) (hy : Initial S U w y)
    (L : IntermediateField B K) [FiniteDimensional B L] (hyL : y ∈ L) :
    d ≤ Module.finrank B L := by
  have hlin : LinearIndependent B (fun i : Fin d => (⟨y,hyL⟩ : L) ^ i.val) := by
    apply LinearIndependent.of_comp L.val.toLinearMap
    exact index_linearIndependent hU hu htiny hw hd B hB y hy
  simpa only [Fintype.card_fin] using hlin.fintype_card_le_finrank

/-- A field of smaller degree cannot contain the proposed element. -/
theorem index_not_mem
    (hU : U ≠ 0) (hu : U ∈ S) (htiny : ∀ v ∈ S, U*v ≠ -1)
    (hw : d.Coprime w) (hd : 0 < d)
    (B : Subfield K) (hB : ∀ c ∈ B, c ≠ 0 → ∃ i j : ℕ, Initial S U (d*i) (U^(d*j)*c))
    (y : K) (hy : Initial S U w y)
    (L : IntermediateField B K) [FiniteDimensional B L] (hL : Module.finrank B L < d) :
    y ∉ L := fun hyL => (Nat.not_le.mpr hL) (index_finrank_le hU hu htiny hw hd B hB y hy L hyL)

end SeamAI
