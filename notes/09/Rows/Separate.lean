module
public import AI.Newton
public import AI.Index
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
A finite separation lemma. The coefficients before the first foreign exponent
belong to the old field. The coefficient at that exponent involves a strictly
smaller support. Minimality bounds the loss incurred on division by it.
-/
@[expose] public section
open Kepler.Moving SeamAI
namespace RowAI
noncomputable section
variable {K : Type} [Field K] {σ : Type} [Fintype σ]

private theorem extract_order {S : Subring K} {t a y : K} {m r : ℕ}
    (hval : ∀ v : K, v ∉ S → v⁻¹ ∈ S) (ht : t ≠ 0)
    (ha : ¬ Scaled S t m a) (hy : Scaled S t (r+m+1) (y + a * t^r)) :
    Initial S t r (-y / a) := by
  have han : a ≠ 0 := fun h => ha (h.symm ▸ scZero S t m)
  have hsmall : t^m / a ∈ S := by
    rw [← inv_div]
    apply hval
    intro h
    exact ha ⟨_, h, (mul_div_cancel₀ a (pow_ne_zero m ht)).symm⟩
  obtain ⟨v,hv,he⟩ := hy
  refine ⟨1, S.one_mem, one_ne_zero, by simp, -(t^m / a * v),
    S.neg_mem (S.mul_mem hsmall hv), ?_⟩
  rw [pow_succ, pow_add] at he
  rw [show y = t^r * t^m * t * v - a * t^r from eq_sub_of_add_eq he]
  field_simp
  <;> ring

private theorem expand_eval (B : Subfield K) (A : σ → K) (b : σ → B)
    (P : σ → Polynomial B) (t : K) (e R : ℕ)
    (hR : ∀ i, (P i).natDegree < R) :
    (∑ i, (b i : K) * (A i * (P i).eval₂ B.subtype (t^e))) =
      ∑ k ∈ Finset.range R, (∑ i, ((b i * (P i).coeff k : B) : K) * A i) * t^(e*k) := by
  simp_rw [fun i => Polynomial.eval₂_eq_sum_range' B.subtype (hR i) (t^e),
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [pow_mul, Subfield.coe_mul]
  change (b i : K) * (A i * (((P i).coeff k : K) * (t^e)^k)) = _
  ring

private theorem cut_eval {S : Subring K} {t : K} {e m w R : ℕ}
    (ht : t ∈ S) (hgap : m+1 ≤ e) (hw : w < R)
    (f : ℕ → K) (hf : ∀ k, f k ∈ S)
    (h : Scaled S t (e*w+m+1) (∑ k ∈ Finset.range R, f k * t^(e*k))) :
    Scaled S t (e*w+m+1)
      ((∑ k ∈ Finset.range w, f k * t^(e*k)) + f w * t^(e*w)) := by
  let g := fun k : ℕ => f k * t^(e*k)
  have htai : Scaled S t (e*w+m+1)
      (∑ k ∈ Finset.range (R-(w+1)), g (w+1+k)) := by
    apply index_scaled_sum
    intro k _
    have hs : Scaled S t (e*(w+1+k)) (g (w+1+k)) :=
      ⟨_, hf _, mul_comm _ _⟩
    apply hs.weaken ht
    rw [Nat.mul_add, Nat.mul_succ]
    omega
  change Scaled S t _ (∑ k ∈ Finset.range R, g k) at h
  rw [← Nat.add_sub_of_le (show w+1 ≤ R from hw), Finset.sum_range_add] at h
  have h' := scAdd h (scNeg htai)
  rw [add_neg_cancel_right, Finset.sum_range_succ] at h'
  exact h'

/-- A non-grid coefficient forces an initial term of forbidden order. -/
theorem separate_rows (B T : Subfield K) (S : Subring K)
    (hBT : B ≤ T) (hBS : B.toSubring ≤ S) (hval : ∀ v : K, v ∉ S → v⁻¹ ∈ S)
    (t : K) (ht : t ≠ 0) (htS : t ∈ S)
    (e D n m : ℕ) (hgap : m+1 < e) (hz : (t^e)^D ∈ T)
    (A : σ → K) (hAT : ∀ i, A i ∈ T) (hAS : ∀ i, A i ∈ S)
    (b : σ → B) (μ : σ) (hb : b μ ≠ 0)
    (hmin : ∀ d : σ → B, d ≠ 0 → Function.support d ⊂ Function.support b →
      ¬ Scaled S t m (∑ i, (d i : K) * A i))
    (P : σ → Polynomial B) (hμ : P μ = 1)
    (hex : ∃ w, w < n ∧ ¬ D ∣ w ∧ ∃ i, b i ≠ 0 ∧ (P i).coeff w ≠ 0)
    (hrel : ∀ r < e*n, Scaled S t r
      (∑ i, (b i : K) * (A i * (P i).eval₂ B.subtype (t^e)))) :
    ∃ w, ¬ D ∣ w ∧ ∃ y ∈ T, Initial S t (e*w) y := by
  classical
  let w := Nat.find hex
  obtain ⟨hw,hd,i,hbi,hpi⟩ := Nat.find_spec hex
  change w < n at hw
  change ¬ D ∣ w at hd
  change (P i).coeff w ≠ 0 at hpi
  have hw0 : w ≠ 0 := fun he => hd (he.symm ▸ dvd_zero D)
  let d := fun (k : ℕ) (j : σ) => b j * (P j).coeff k
  let f := fun k : ℕ => ∑ j, (d k j : K) * A j
  have hne : d w ≠ 0 := fun he => mul_ne_zero hbi hpi (congrFun he i)
  have hsub : Function.support (d w) ⊂ Function.support b := by
    refine ⟨fun j hj => ?_, fun h => ?_⟩
    · exact left_ne_zero_of_mul (show b j * (P j).coeff w ≠ 0 from hj)
    · have hn : d w μ ≠ 0 := h hb
      exact hn (by simp [d, hμ, Polynomial.coeff_one, hw0, Ne.symm hw0])
  have hsmall : ¬ Scaled S t m (f w) := hmin _ hne hsub
  have hfT (k : ℕ) : f k ∈ T :=
    T.sum_mem fun j _ => T.mul_mem (hBT (d k j).property) (hAT j)
  have hfS (k : ℕ) : f k ∈ S :=
    S.sum_mem fun j _ => S.mul_mem (hBS (d k j).property) (hAS j)
  let y := ∑ k ∈ Finset.range w, f k * t^(e*k)
  have hy : y ∈ T := by
    apply T.sum_mem
    intro k hk
    have hkw := Finset.mem_range.mp hk
    by_cases hD : D ∣ k
    · obtain ⟨a,rfl⟩ := hD
      rw [pow_mul, pow_mul]
      exact T.mul_mem (hfT _) (T.pow_mem hz a)
    · have hk0 : f k = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hzj : d k j = 0 := by
          by_contra h
          exact Nat.find_min hex hkw ⟨hkw.trans hw,hD,j,
            left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
        rw [hzj, Subfield.coe_zero, zero_mul]
      rw [hk0, zero_mul]
      exact T.zero_mem
  refine ⟨w,hd,-y / f w,T.div_mem (T.neg_mem hy) (hfT w), ?_⟩
  apply extract_order hval ht hsmall
  let R := w + 1 + Finset.univ.sup (fun j => (P j).natDegree)
  have hR (j : σ) : (P j).natDegree < R := by
    have hj := Finset.le_sup (f := fun j => (P j).natDegree) (Finset.mem_univ j)
    dsimp only [R]
    omega
  have hr : e*w+m+1 < e*n := by
    have he := Nat.mul_le_mul_left e (show w+1 ≤ n from hw)
    rw [Nat.mul_succ] at he
    omega
  have he := hrel _ hr
  rw [expand_eval B A b P t e R hR] at he
  exact cut_eval htS hgap.le (show w < R by unfold R; omega) f hfS he

end
end RowAI
