module
public import Rows.CollisionFilter
public import Rows.Defs
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
Separation of two distinct monomials in the row products.

We use the weight m * tick M m, for the smallest active row m, and multiply
it by 1 + a R, where R = 6 ∏ i, s i.  The active divisibilities are unchanged.
The test in CollisionFilter detects a nonzero combination of triples of
exponents.  CollisionVander turns this into one of at most 3M evaluations.
-/
@[expose] public section
open Filter Topology
namespace RowAI
namespace Collision
noncomputable section

variable {ι K : Type} [Fintype ι] [Field K]

lemma first_weight [CharZero K] (s : ι → ℕ) (hs : ∀ i, 0 < s i)
    (hinj : Function.Injective s) (ν μ : ι →₀ ℕ) (hne : ν ≠ μ) :
    ∃ m, 0 < m ∧ logWeight K s ν μ m ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, ν i ≠ μ i := by
    by_contra! hp
    exact hne (Finsupp.ext hp)
  let S := Finset.univ.filter (fun i => ν i ≠ μ i)
  have hn : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image s hn
  have hj' := (Finset.mem_filter.mp hj).2
  refine ⟨s j, hs j, ?_⟩
  rw [logWeight,Finset.sum_eq_single j]
  · rw [ite_eq_left (dvd_refl _)]
    exact mul_ne_zero (sub_ne_zero.mpr (fun e => hj' (Nat.cast_injective (R:=K) e)))
      (Nat.cast_ne_zero.mpr (hs j).ne')
  · intro k hk hkj
    by_cases hkd : s k ∣ s j
    · have he : ν k = μ k := by
        by_contra hnk
        exact hkj (hinj (le_antisymm (Nat.le_of_dvd (hs j) hkd)
          (hmin k (Finset.mem_filter.mpr ⟨hk,hnk⟩))))
      simp [he]
    · exact ite_eq_right hkd
  · exact fun h => False.elim (h (Finset.mem_univ _))

lemma twist_weight (s : ι → ℕ) (ν μ : ι →₀ ℕ) (m p : ℕ)
    (hc : ∀ i, Nat.Coprime (s i) p) :
    logWeight K s ν μ (p*m) = logWeight K s ν μ m := by
  unfold logWeight
  apply Finset.sum_congr rfl
  intro i _
  simp only [(hc i).dvd_mul_left]

lemma tick_pos (M j : ℕ) : 0 < tick M j := by
  unfold tick
  positivity

lemma twist_tick {p : ℕ} (hp2 : Nat.Coprime 2 p) (hp3 : Nat.Coprime 3 p) (M j : ℕ) :
    Nat.Coprime (tick M j) p :=
  (hp3.pow_left j).mul_left (hp2.pow_left (M-j))

lemma twist_coprime {r R : ℕ} (h : r ∣ R) (n : ℕ) :
    Nat.Coprime r (R*n+1) := by
  have hc : Nat.Coprime (R*n+1) (R*n) :=
    Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  exact Nat.Coprime.of_dvd_left (dvd_mul_of_dvd_left h n) hc.symm

lemma exterior {p M m : ℕ} (hp : Nat.Coprime 2 p) (hm : m ≤ M) (hm0 : 0 < m) :
    ¬2^M ∣ p * (m * tick M m) := by
  intro h
  have hv : 2^M ∣ m * tick M m := (hp.pow_left M).dvd_mul_left.mp h
  have hpow : 2^M = 2^m * 2^(M-m) := by
    rw [← pow_add,Nat.add_sub_of_le hm]
  rw [hpow, tick, ← mul_assoc] at hv
  have h1 : 2^m ∣ m*3^m :=
    Nat.dvd_of_mul_dvd_mul_right (pow_pos (by decide : 0 < 2) _) hv
  have h2 : Nat.Coprime (2^m) (3^m) :=
    ((show Nat.Coprime 2 3 by decide).pow_left m).pow_right m
  have h3 := h2.dvd_mul_right.mp h1
  exact Nat.lt_two_pow_self.not_ge (Nat.le_of_dvd hm0 h3)

lemma large_window (C : ℕ) : ∀ᶠ M : ℕ in atTop, C * M * 2^M < 3^M := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1
    (show (1:ℝ)<3/2 by norm_num)).const_mul (C : ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with M hM
  change (C:ℝ) * ((M:ℝ)^1 / ((3:ℝ)/2)^M) < 1 at hM
  rw [pow_one, div_pow, div_div_eq_mul_div, ← mul_div_assoc,
    div_lt_iff₀ (by positivity), one_mul, ← mul_assoc] at hM
  exact_mod_cast hM

lemma candidates (R m : ℕ) : ∀ᶠ M : ℕ in atTop,
    m < M ∧ ∀ n : ℕ, n < M*3 → (R*n+1) * (m * tick M m) < 3^M := by
  filter_upwards [eventually_gt_atTop m,large_window ((R*3+1)*(m*3^m))] with M hM hB
  refine ⟨hM, ?_⟩
  intro n hn
  have hp : R*n+1 ≤ (R*3+1) * M := by
    calc
      _ ≤ R*(M*3)+M := Nat.add_le_add (Nat.mul_le_mul_left _ hn.le) (by omega)
      _ = _ := by ring
  calc
    _ = (R*n+1) * (m * 3^m) * 2^(M-m) := by unfold tick; ring
    _ ≤ ((R*3+1)*M)*(m * 3^m)*2^M :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hp) (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    _ = ((R*3+1)*(m*3^m))*M*2^M := by ring
    _ < 3^M := hB

lemma tri_eval {α : K} (ha : α ≠ 0) (d p v : ℕ) (hv : 1 ≤ v) (a : K) :
    (∑ b : Fin 3, triCoeff a b * α ^ (p * triExp d v b)) =
      a * (α^(p*d) + (α^(p*d))⁻¹ - 2) * (α^v)^(p*d) := by
  obtain ⟨k,rfl⟩ : ∃ k, v = k+1 := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
  have he (b : Fin 3) : α ^ (p * triExp d (k+1) b) = (α^(p*d))^(k+b.val) := by
    rw [triExp,← mul_assoc,show k+1+b.val-1 = k+b.val by omega,pow_mul α (p*d)]
  have hf : (α^(k+1))^(p*d) = (α^(p*d))^(k+1) := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm (k+1)]
  rw [hf,Fin.sum_univ_three,he,he,he]
  let z := α^(p*d)
  have hz : z ≠ 0 := pow_ne_zero _ ha
  change triCoeff a 0 * z^(k+(0:Fin 3).val) +
      triCoeff a 1 * z^(k+(1:Fin 3).val) +
      triCoeff a 2 * z^(k+(2:Fin 3).val) =
      a * (z + z⁻¹ - 2) * z^(k+1)
  rw [show triCoeff a 0 = a by norm_num [triCoeff],
    show triCoeff a 1 = -2*a by simp [triCoeff],
    show triCoeff a 2 = a by norm_num [triCoeff]]
  change a * z^k + -2*a * z^(k+1) + a * z^(k+2) = a * (z + z⁻¹ - 2) * z^(k+1)
  rw [pow_add z k 2,pow_succ z k]
  field_simp
  <;> ring

def coeff (K : Type) [Field K] (s : ι → ℕ) (ν μ : ι →₀ ℕ) (M w j : ℕ) : K :=
  if tick M j ∣ w then
    (tick M j : K) * logWeight K s ν μ (w / tick M j)
  else 0

lemma triple_sum {α : K} (ha : α ≠ 0) (s : ι → ℕ) (ν μ : ι →₀ ℕ)
    (M w p : ℕ) (v : ℕ → ℕ) (hv : ∀ j, 1 ≤ v j)
    (hp2 : Nat.Coprime 2 p) (hp3 : Nat.Coprime 3 p)
    (hc : ∀ i, Nat.Coprime (s i) p) :
    (∑ x ∈ Finset.range M ×ˢ (Finset.univ : Finset (Fin 3)),
      triCoeff (coeff K s ν μ M w x.1) x.2 *
        α^(p * triExp (w / tick M x.1) (v x.1) x.2)) =
      logSum α s ν μ M (fun j => α^(v j)) (p*w) := by
  rw [Finset.sum_product,logSum]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ b : Fin 3, triCoeff (coeff K s ν μ M w j) b *
        α^(p * triExp (w / tick M j) (v j) b)) = _
  rw [tri_eval ha _ _ _ (hv j)]
  have hd : tick M j ∣ p*w ↔ tick M j ∣ w :=
    (twist_tick hp2 hp3 M j).dvd_mul_left
  by_cases hj : tick M j ∣ w
  · simp only [coeff,ite_eq_left hj,ite_eq_left (hd.mpr hj),
      Nat.mul_div_assoc p hj,twist_weight (K:=K) s ν μ (w / tick M j) p hc]
  · simp only [coeff,ite_eq_right hj,ite_eq_right (mt hd.mp hj),zero_mul]

end
end Collision

open Collision

theorem row_collision {ι : Type} [Fintype ι] {E : Subfield ℂ} {α : E}
    (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (s : ι → ℕ) (hs : ∀ i, 0<s i)
    (hinj : Function.Injective s) (ν μ : ι →₀ ℕ) (hne : ν ≠ μ) :
    ∀ᶠ M : ℕ in atTop, ∀ v : ℕ → ℕ, (∀ j, 2 ≤ v j) →
      ∃ w, w < 3^M ∧ ¬2^M ∣ w ∧ logSum α s ν μ M (fun j => α^(v j)) w ≠ 0 := by
  classical
  obtain ⟨m,hm,hw⟩ := first_weight (K:=E) s hs hinj ν μ hne
  let R := 6 * ∏ i, s i
  have hR : 0 < R := Nat.mul_pos (by decide : 0 < 6)
    (Finset.prod_pos (fun i _ => hs i))
  filter_upwards [candidates R m] with M hM
  intro v hv
  let w := m * tick M m
  have hw0 : 0 < w := Nat.mul_pos hm (tick_pos M m)
  let d := fun j => w / tick M j
  let c := coeff E s ν μ M w
  have hd (j : ℕ) (_ : j < M) (hj : c j ≠ 0) : d j * tick M j = w := by
    by_cases hj' : tick M j ∣ w
    · exact Nat.div_mul_cancel hj'
    · exact False.elim (hj (by simp only [c,coeff,ite_eq_right hj']))
  have hc : ∃ j, j < M ∧ c j ≠ 0 := by
    refine ⟨m,hM.1,?_⟩
    have hwt : tick M m ∣ w := dvd_mul_left _ _
    unfold c coeff
    rw [ite_eq_left hwt, show w / tick M m = m from Nat.mul_div_cancel m (tick_pos M m)]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (tick_pos M m).ne') hw
  have hv' : ∀ j, 1 ≤ v j := fun j => le_trans (by decide) (hv j)
  obtain ⟨φ,hφ⟩ := detect hw0 d v hv' c hd hc
  obtain ⟨n,hn,hne'⟩ := power_test ha ha1
    (Finset.range M ×ˢ (Finset.univ : Finset (Fin 3)))
    (fun x => triExp (d x.1) (v x.1) x.2)
    (fun x => triCoeff (c x.1) x.2) φ hR hφ
  have hn' : n < M*3 := by
    simpa only [Finset.card_product,Finset.card_range,Finset.card_univ,Fintype.card_fin] using hn
  let p := R*n+1
  have hp2 : Nat.Coprime 2 p := twist_coprime (dvd_mul_of_dvd_left (by decide : 2 ∣ 6) _) n
  have hp3 : Nat.Coprime 3 p := twist_coprime (dvd_mul_of_dvd_left (by decide : 3 ∣ 6) _) n
  have hp (i : ι) : Nat.Coprime (s i) p :=
    twist_coprime (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem s (Finset.mem_univ i)) 6) n
  refine ⟨p*w,hM.2 n hn',exterior hp2 hM.1.le hm,?_⟩
  rw [← triple_sum ha s ν μ M w p v hv' hp2 hp3 hp]
  exact hne'

end RowAI
