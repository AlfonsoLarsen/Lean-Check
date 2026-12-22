module
public import Setup

@[expose] public section

/-! # Labelled choices in a finite polynomial expansion

Every slot records a boundary index. Equal boundary positions therefore
retain their multiplicities, including in the integral numerator bound.
-/

open Finset
noncomputable section
namespace PowerSeam

abbrev Words (S : Finset ℕ) (s : Finset (ℕ → ℕ)) (c N : ℕ) :=
  Σ e : ↥s, Word S c N e.val

def factor {S : Finset ℕ} {c N : ℕ} {e : ℕ → ℕ}
    (P : DataSet) (p : (ℕ → ℕ) → ℤ) (w : Word S c N e) : ℝ :=
  (p e : ℝ) * ∏ n : ↥S, ∏ i : Fin (e n.val), coeff P n (w n i).val

theorem expansion (S : Finset ℕ) (s : Finset (ℕ → ℕ)) (P : DataSet)
    (p : (ℕ → ℕ) → ℤ) (c N : ℕ) :
    poly S s p (fun n => cut P n c N) =
      ∑ w : Words S s c N, factor P p w.2 / (10:ℝ)^(expo w.2) := by
  classical
  unfold poly
  rw [Fintype.sum_sigma, ← Finset.sum_attach]
  change (∑ t : ↥s, (p t.val : ℝ) * monoVal S (fun n => cut P n c N) t.val) = _
  refine sum_congr rfl ?_
  intro t _
  simp only [monoVal, cut, Fintype.sum_pow]
  rw [Fintype.prod_sum (κ := fun n : ↥S => Fin (t.val n.val) → Fin (c*N+1))
    (fun n f => ∏ i : Fin (t.val n.val),
      coeff P n (f i).val / (10:ℝ)^Seam.len (n.val-1) (f i).val), Finset.mul_sum]
  refine sum_congr rfl ?_
  intro w _
  simp only [factor, expo, prod_div_distrib, prod_pow_eq_pow_sum, mul_div_assoc]

variable {S : Finset ℕ} {c N : ℕ} {e : ℕ → ℕ}

theorem factor_pos (P : DataSet) (p : (ℕ → ℕ) → ℤ) (w : Word S c N e)
    (hp : 0 < p e * (-1:ℤ)^(degree S e)) (hw : ∀ n i, 0 < (w n i).val) :
    0 < factor P p w := by
  have hu : 0 < ∏ n : ↥S, ∏ i : Fin (e n.val), -coeff P n (w n i).val := by
    refine prod_pos fun n _ => prod_pos fun i _ => neg_pos.mpr ?_
    have hi := hw n i
    cases h : (w n i).val with
    | zero => omega
    | succ k =>
      unfold coeff
      exact_mod_cast (P (n.val-1)).negative k
  have hp' : 0 < (p e:ℝ) * (-1:ℝ)^(degree S e) := by exact_mod_cast hp
  simp only [prod_neg, card_univ, Fintype.card_fin, prod_mul_distrib,
    prod_pow_eq_pow_sum] at hu
  have hs : (-1:ℝ)^(degree S e) * (-1:ℝ)^(degree S e) = 1 := by
    rw [← mul_pow]
    simp
  change 0 < (-1:ℝ)^(degree S e) *
    (∏ n : ↥S, ∏ i : Fin (e n.val), coeff P n (w n i).val) at hu
  have h := mul_pos hp' hu
  rw [← mul_assoc, mul_assoc (p e : ℝ), hs, mul_one] at h
  exact h

theorem factor_bound (P : DataSet) (p : (ℕ → ℕ) → ℤ) (w : Word S c N e)
    (B H : ℕ) (hp : (p e).natAbs ≤ 10^H)
    (hb : ∀ n ∈ S, ∀ h : ℕ, |coeff P n h| ≤ (B:ℝ)) :
    |factor P p w| ≤ (10:ℝ)^H * (B:ℝ)^(degree S e) := by
  have hp' : |(p e : ℝ)| ≤ (10:ℝ)^H := by
    simpa using (Nat.cast_le (α := ℝ)).mpr hp
  unfold factor
  rw [abs_mul]
  refine mul_le_mul hp' ?_ (abs_nonneg _) (by positivity)
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ n : ↥S, (B:ℝ)^(e n.val) := by
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
      intro n _
      rw [Finset.abs_prod]
      calc
        _ ≤ ∏ _ : Fin (e n.val), (B:ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
            (fun i _ => hb n.val n.property (w n i).val)
        _ = _ := by simp
    _ = _ := by simp only [prod_pow_eq_pow_sum, degree]

theorem factor_den (P : DataSet) (p : (ℕ → ℕ) → ℤ) (w : Word S c N e)
    (q d : ℕ) (hd : degree S e ≤ d)
    (hq : ∀ n ∈ S, ∀ h : Fin (c*N+1), ∃ z : ℤ, (q:ℝ) * coeff P n h.val = (z:ℝ)) :
    ∃ z : ℤ, (q:ℝ)^d * factor P p w = (z:ℝ) := by
  have ha : ∀ n : ↥S, ∀ i : Fin (e n.val), ∃ z : ℤ,
      (q:ℝ) * coeff P n (w n i).val = (z:ℝ) :=
    fun n i => hq n.val n.property (w n i)
  choose a ha' using ha
  refine ⟨(q:ℤ)^(d-degree S e) * p e * (∏ n : ↥S, ∏ i : Fin (e n.val), a n i), ?_⟩
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_prod, ← ha',
    prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum]
  conv_lhs => rw [← Nat.add_sub_of_le hd, pow_add]
  unfold factor degree
  ring

theorem card_words (S : Finset ℕ) (s : Finset (ℕ → ℕ)) (c N d : ℕ)
    (hd : ∀ e ∈ s, degree S e ≤ d) :
    Fintype.card (Words S s c N) ≤ s.card * (c*N+1)^d := by
  classical
  unfold Words
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : ↥s, (c*N+1)^d := by
      refine sum_le_sum ?_
      intro t _
      unfold Word
      rw [Fintype.card_pi]
      simp only [Fintype.card_fun, Fintype.card_fin, prod_pow_eq_pow_sum]
      exact Nat.pow_le_pow_right (by omega) (hd _ t.property)
    _ = _ := by simp

end PowerSeam
end

#print axioms PowerSeam.expansion
#print axioms PowerSeam.factor_pos
#print axioms PowerSeam.factor_bound
#print axioms PowerSeam.factor_den
#print axioms PowerSeam.card_words
