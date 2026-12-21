module
public import AI.Obstruction
public import AI.Newton
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Set.Card

/-!
Finite-dimensional stabilization of the coefficient spaces of eventual relations.
A single finite precision detects every nonzero proper sub-support of a minimal
all-orders relation. No bounds on the coefficients are needed beyond membership in B.
-/
@[expose] public section
open Filter Kepler.Moving SeamAI
namespace RowAI
noncomputable section

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

/-- At each precision the eventual linear relations form a subspace. -/
private def relationSpace (B : Subfield K) (S : Subring K) (x : K)
    (hBS : B.toSubring ≤ S) (Z : ℕ → ι → K) (n : ℕ) : Submodule B (ι → B) where
  carrier := {c | ∀ᶠ j in atTop, Scaled S x n (∑ i, (c i : K) * Z j i)}
  zero_mem' := by
    change ∀ᶠ j in atTop, Scaled S x n (∑ i, ((0 : ι → B) i : K) * Z j i)
    refine Eventually.of_forall fun j => ?_
    simpa only [Pi.zero_apply, Subfield.coe_zero, zero_mul, Finset.sum_const_zero]
      using (scZero S x n)
  add_mem' := by
    intro c d hc hd
    change ∀ᶠ j in atTop, Scaled S x n (∑ i, (c i : K) * Z j i) at hc
    change ∀ᶠ j in atTop, Scaled S x n (∑ i, (d i : K) * Z j i) at hd
    change ∀ᶠ j in atTop, Scaled S x n (∑ i, ((c + d) i : K) * Z j i)
    refine (Eventually.and hc hd).mono fun j hj => ?_
    simpa only [Pi.add_apply, Subfield.coe_add, add_mul, Finset.sum_add_distrib]
      using (scAdd hj.1 hj.2)
  smul_mem' := by
    intro b c hc
    change ∀ᶠ j in atTop, Scaled S x n (∑ i, (c i : K) * Z j i) at hc
    change ∀ᶠ j in atTop, Scaled S x n (∑ i, ((b • c) i : K) * Z j i)
    refine Eventually.mono hc fun j hj => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Subfield.coe_mul, mul_assoc, ← Finset.mul_sum]
    rw [mul_comm]
    exact scMul hj (hBS b.property)

/-- Once the dimension is minimal, the descending chain cannot drop again. -/
theorem relation_stabilizes (B : Subfield K) (S : Subring K) (x : K)
    (hBS : B.toSubring ≤ S) (hx : x ∈ S) (Z : ℕ → ι → K) :
    ∃ N : ℕ, ∀ d : ι → B,
      (∀ᶠ j in atTop, Scaled S x N (∑ i, (d i : K) * Z j i)) →
      ∀ n : ℕ, ∀ᶠ j in atTop, Scaled S x n (∑ i, (d i : K) * Z j i) := by
  classical
  let V := relationSpace B S x hBS Z
  have ha : Antitone V := by
    intro n m hnm d hd
    change ∀ᶠ j in atTop, Scaled S x m (∑ i, (d i : K) * Z j i) at hd
    exact hd.mono fun _ hj => hj.weaken hx hnm
  have hh : ∃ r : ℕ, ∃ n : ℕ, Module.finrank B (V n) = r := ⟨_, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hh
  refine ⟨N, ?_⟩
  intro d hd n
  change d ∈ V N at hd
  change d ∈ V n
  rcases le_total n N with h | h
  · exact ha h hd
  · have he : V n = V N := by
      apply Submodule.eq_of_le_of_finrank_le (ha h)
      rw [hN]
      exact Nat.find_min' hh ⟨n, rfl⟩
    rw [he]
    exact hd

/-- Choose a relation of least support, with a uniform obstruction to
all relations on strictly smaller supports at one and the same precision. -/
theorem minimal_relation (B : Subfield K) (S : Subring K) (x : K)
    (hBS : B.toSubring ≤ S) (hx : x ∈ S) (Z : ℕ → ι → K)
    (hrel : ∃ c : ι → B, c ≠ 0 ∧
      ∀ n : ℕ, ∀ᶠ j in atTop, Scaled S x n (∑ i, (c i : K) * Z j i)) :
    ∃ c : ι → B, c ≠ 0 ∧
      (∀ n : ℕ, ∀ᶠ j in atTop, Scaled S x n (∑ i, (c i : K) * Z j i)) ∧
      ∃ N : ℕ, ∀ d : ι → B, d ≠ 0 → Function.support d ⊂ Function.support c →
        ¬ (∀ᶠ j in atTop, Scaled S x N (∑ i, (d i : K) * Z j i)) := by
  classical
  have hm : ∃ m : ℕ, ∃ c : ι → B, c ≠ 0 ∧
      (∀ n : ℕ, ∀ᶠ j in atTop, Scaled S x n (∑ i, (c i : K) * Z j i)) ∧
      (Function.support c).ncard = m := by
    obtain ⟨c, hc, he⟩ := hrel
    exact ⟨_, c, hc, he, rfl⟩
  obtain ⟨c, hc, he, hsize⟩ := Nat.find_spec hm
  obtain ⟨N, hN⟩ := relation_stabilizes B S x hBS hx Z
  refine ⟨c, hc, he, N, ?_⟩
  intro d hd hs hdN
  have hlt := Set.ncard_lt_ncard hs (Set.toFinite _)
  rw [hsize] at hlt
  exact Nat.find_min hm hlt ⟨d, hd, hN d hdN, rfl⟩

end
end RowAI
