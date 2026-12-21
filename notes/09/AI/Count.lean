module

public import AI.MomentTails

/-! Box counts and height bounds for the free coordinates plus a dependent one. -/

@[expose] public section
open Filter Topology Height
namespace SeamAI

theorem many_parameters (m W H : ℕ) :
    ∃ D : ℕ, 0 < D ∧ W * ((m+1)*H*((m+1)*D+1)^m) < D*D^m := by
  let D := W*(m+1)*H*(m+2)^m + 1
  have hd : 0 < D := Nat.succ_pos _
  refine ⟨D,hd,?_⟩
  have h : (m+1)*D+1 ≤ (m+2)*D := by
    rw [show (m+2)*D = (m+1)*D + D by ring]
    exact Nat.add_le_add_left hd _
  calc
    _ ≤ W * ((m+1)*H*((m+2)*D)^m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h m))
    _ = W*(m+1)*H*(m+2)^m * D^m := by rw [mul_pow]; ring
    _ < D * D^m := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hd _)

theorem option_product {K : Type} [Field K] {ι : Type} [Fintype ι] {D : ℕ}
    (j : Fin D) (k : ι → Fin D) (X : Option ι → K) :
    ∃ p : Option ι → ℕ, (∑ i, p i) ≤ (Fintype.card ι+1)*D ∧
      (∏ i, X i ^ p i) = (X none)^j.val * ∏ i, (X (some i))^(k i).val := by
  let p : Option ι → ℕ := fun i => Option.elim i j.val (fun l => (k l).val)
  refine ⟨p,?_,Fintype.prod_option (fun i => X i ^ p i)⟩
  have h : ∀ i ∈ Finset.univ, p i ≤ D := by
    rintro (_|i) _
    · exact j.isLt.le
    · exact (k i).isLt.le
  simpa only [Finset.card_univ, Fintype.card_option, smul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ p D h

theorem option_budget {ι : Type} [Fintype ι] {E : Subfield ℂ} [NumberField E]
    {u : ℕ → ℕ} (α : E) (s : ι → ℕ) (t : ℕ)
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    {r : ℝ} (hr : 1 < r) (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (momPref α u t k) +
      ∑ i, logHeight₁ (momPref α u (s i) k) ≤ C * (u k : ℝ) := by
  obtain ⟨A,hA,ht⟩ := momPref_budget α t hu hp hr hl
  choose B hB hs using fun i => momPref_budget α (s i) hu hp hr hl
  have hnonneg : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => (hB i).le
  refine ⟨A + ∑ i, B i, add_pos_of_pos_of_nonneg hA hnonneg, fun k => ?_⟩
  rw [add_mul, Finset.sum_mul]
  exact add_le_add (ht k) (Finset.sum_le_sum fun i _ => hs i k)

end SeamAI
