module
public import Rows.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! A finite interpolation test. Equal exponents need not be removed before
applying the test. We eliminate one node at a time. -/
@[expose] public section
open Filter Topology
namespace RowAI
namespace Collision
noncomputable section
variable {K : Type} [Field K] {ι : Type}

lemma interpolation (s : Finset ι) (x : ι → K) (a y : ι → K)
    (hxy : ∀ i j, x i = x j → y i = y j)
    (h : ∀ n : ℕ, n < s.card → ∑ i ∈ s, a i * x i ^ n = 0) :
    ∑ i ∈ s, a i * y i = 0 := by
  classical
  induction s using Finset.induction_on generalizing a y with
  | empty => simp
  | @insert b s hb ih =>
    have h0 := h 0 (by simp [hb])
    simp only [pow_zero, mul_one] at h0
    let a' := fun i => a i * (x i - x b)
    let y' := fun i => (y i - y b) / (x i - x b)
    have h1 (i j : ι) (hij : x i = x j) : y' i = y' j := by
      simp only [y',hij,hxy i j hij]
    have h2 (n : ℕ) (hn : n < s.card) : ∑ i ∈ s, a' i * x i ^ n = 0 := by
      have hnp : n+1 < (insert b s).card := by simpa [hb] using hn
      have hh : ∑ i ∈ insert b s, a' i * x i ^ n =
          (∑ i ∈ insert b s, a i * x i ^ (n+1)) -
          x b * ∑ i ∈ insert b s, a i * x i ^ n := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp [a']
        ring
      rw [h _ hnp,h _ (by omega), Finset.sum_insert hb] at hh
      simpa [a'] using hh
    have hz : ∑ i ∈ insert b s, a' i * y' i = 0 := by
      rw [Finset.sum_insert hb, ih a' y' h1 h2]
      simp [a']
    have h3 (i : ι) : a' i * y' i = a i * y i - a i * y b := by
      dsimp [a',y']
      by_cases hx : x i = x b
      · simp [hxy i b hx,hx]
      · field_simp [sub_ne_zero.mpr hx]
    simp only [h3,Finset.sum_sub_distrib,← Finset.sum_mul,h0,zero_mul,sub_zero] at hz
    exact hz

lemma power_test {E : Subfield ℂ} {α : E} (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (s : Finset ι) (d : ι → ℕ) (a : ι → E) (φ : ℕ → E)
    {R : ℕ} (hR : 0 < R) (hne : ∑ i ∈ s, a i * φ (d i) ≠ 0) :
    ∃ n : ℕ, n < s.card ∧
      ∑ i ∈ s, a i * α ^ ((R * n + 1) * d i) ≠ 0 := by
  by_contra! h
  have hp : 0 < ‖(α:ℂ)‖ := norm_pos_iff.mpr (fun he => ha (Subtype.ext he))
  let x := fun i => α ^ (R * d i)
  let b := fun i => a i * α ^ (d i)
  let y := fun i => φ (d i) / α ^ (d i)
  have hx (i j : ι) (he : x i = x j) : y i = y j := by
    have he' := congrArg (fun c : E => ‖(c : ℂ)‖) he
    change ‖E.subtype (α ^ (R*d i))‖ = ‖E.subtype (α ^ (R*d j))‖ at he'
    rw [map_pow,map_pow,norm_pow,norm_pow] at he'
    have hd : d i = d j := Nat.mul_left_cancel hR ((pow_right_strictAnti₀ hp ha1).injective he')
    simp [y,hd]
  have hs (n : ℕ) (hn : n < s.card) : ∑ i ∈ s, b i * x i ^ n = 0 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (h n hn)
    intro i _
    simp only [x,b,← pow_mul, mul_assoc, ← pow_add]
    congr 2
    ring
  have hi := interpolation s x b y hx hs
  apply hne
  refine Eq.trans (Finset.sum_congr rfl ?_) hi
  intro i _
  dsimp [b,y]
  field_simp

end
end Collision
end RowAI
