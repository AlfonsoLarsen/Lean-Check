module
public import Rows.CollisionFilter
public import Rows.Defs
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
Separation of two distinct monomials in the row products.

We use the weight m * tick R M m, for the smallest active row m, and multiply
it by 1 + a D, where D = q p ∏ i, s i.  The active divisibilities are unchanged.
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

lemma tick_pos (R : Ratio) (M j : ℕ) : 0 < tick R M j := by
  exact Nat.mul_pos (pow_pos R.ppos _) (pow_pos R.qpos _)

lemma twist_tick (R : Ratio) {p : ℕ} (hpq : Nat.Coprime R.q p) (hpp : Nat.Coprime R.p p) (M j : ℕ) :
    Nat.Coprime (tick R M j) p :=
  (hpp.pow_left j).mul_left (hpq.pow_left (M-j))

lemma twist_coprime {r R : ℕ} (h : r ∣ R) (n : ℕ) :
    Nat.Coprime r (R*n+1) := by
  have hc : Nat.Coprime (R*n+1) (R*n) :=
    Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  exact Nat.Coprime.of_dvd_left (dvd_mul_of_dvd_left h n) hc.symm

lemma exterior (R : Ratio) {p M m : ℕ} (hp : Nat.Coprime R.q p) (hm : m ≤ M) (hm0 : 0 < m) :
    ¬R.q^M ∣ p * (m * tick R M m) := by
  intro h
  have hv : R.q^M ∣ m * tick R M m := (hp.pow_left M).dvd_mul_left.mp h
  have hpow : R.q^M = R.q^m * R.q^(M-m) := by
    rw [← pow_add,Nat.add_sub_of_le hm]
  rw [hpow, tick, ← mul_assoc] at hv
  have h1 : R.q^m ∣ m*R.p^m :=
    Nat.dvd_of_mul_dvd_mul_right (pow_pos R.qpos _) hv
  have h2 : Nat.Coprime (R.q^m) (R.p^m) :=
    (R.cop.pow_left m).pow_right m
  have h3 := h2.dvd_mul_right.mp h1
  exact (Nat.lt_pow_self R.hq).not_ge (Nat.le_of_dvd hm0 h3)

lemma large_window (R : Ratio) (C : ℕ) : ∀ᶠ M : ℕ in atTop, C * M * R.q^M < R.p^M := by
  have := R.ppos
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 R.gt).const_mul (C : ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with M hM
  change (C:ℝ) * ((M:ℝ)^1 / ((R.p:ℝ)/R.q)^M) < 1 at hM
  rw [pow_one, div_pow, div_div_eq_mul_div, ← mul_div_assoc,
    div_lt_iff₀ (by positivity), one_mul, ← mul_assoc] at hM
  exact_mod_cast hM

lemma candidates (R : Ratio) (D m : ℕ) : ∀ᶠ M : ℕ in atTop,
    m < M ∧ ∀ n : ℕ, n < M*3 → (D*n+1) * (m * tick R M m) < R.p^M := by
  filter_upwards [eventually_gt_atTop m,large_window R ((D*3+1)*(m*R.p^m))] with M hM hB
  refine ⟨hM, ?_⟩
  intro n hn
  have hp : D*n+1 ≤ (D*3+1) * M := by
    calc
      _ ≤ D*(M*3)+M := Nat.add_le_add (Nat.mul_le_mul_left _ hn.le) (by omega)
      _ = _ := by ring
  calc
    _ = (D*n+1) * (m * R.p^m) * R.q^(M-m) := by unfold tick; ring
    _ ≤ ((D*3+1)*M)*(m * R.p^m)*R.q^M :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hp) (Nat.pow_le_pow_right R.qpos (Nat.sub_le _ _))
    _ = ((D*3+1)*(m*R.p^m))*M*R.q^M := by ring
    _ < R.p^M := hB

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
  ring

def coeff (R : Ratio) (K : Type) [Field K] (s : ι → ℕ) (ν μ : ι →₀ ℕ) (M w j : ℕ) : K :=
  if tick R M j ∣ w then
    (tick R M j : K) * logWeight K s ν μ (w / tick R M j)
  else 0

lemma triple_sum (R : Ratio) {α : K} (ha : α ≠ 0) (s : ι → ℕ) (ν μ : ι →₀ ℕ)
    (M w p : ℕ) (v : ℕ → ℕ) (hv : ∀ j, 1 ≤ v j)
    (hpq : Nat.Coprime R.q p) (hpp : Nat.Coprime R.p p)
    (hc : ∀ i, Nat.Coprime (s i) p) :
    (∑ x ∈ Finset.range M ×ˢ (Finset.univ : Finset (Fin 3)),
      triCoeff (coeff R K s ν μ M w x.1) x.2 *
        α^(p * triExp (w / tick R M x.1) (v x.1) x.2)) =
      logSum R α s ν μ M (fun j => α^(v j)) (p*w) := by
  rw [Finset.sum_product,logSum]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ b : Fin 3, triCoeff (coeff R K s ν μ M w j) b *
        α^(p * triExp (w / tick R M j) (v j) b)) = _
  rw [tri_eval ha _ _ _ (hv j)]
  have hd : tick R M j ∣ p*w ↔ tick R M j ∣ w :=
    (twist_tick R hpq hpp M j).dvd_mul_left
  by_cases hj : tick R M j ∣ w
  · simp only [coeff,ite_eq_left hj,ite_eq_left (hd.mpr hj),
      Nat.mul_div_assoc p hj,twist_weight (K:=K) s ν μ (w / tick R M j) p hc]
  · simp only [coeff,ite_eq_right hj,ite_eq_right (mt hd.mp hj),zero_mul]

end
end Collision

open Collision

theorem row_collision (R : Ratio) {ι : Type} [Fintype ι] {E : Subfield ℂ} {α : E}
    (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (s : ι → ℕ) (hs : ∀ i, 0<s i)
    (hinj : Function.Injective s) (ν μ : ι →₀ ℕ) (hne : ν ≠ μ) :
    ∀ᶠ M : ℕ in atTop, ∀ v : ℕ → ℕ, (∀ j, 2 ≤ v j) →
      ∃ w, w < R.p^M ∧ ¬R.q^M ∣ w ∧ logSum R α s ν μ M (fun j => α^(v j)) w ≠ 0 := by
  classical
  obtain ⟨m,hm,hw⟩ := first_weight (K:=E) s hs hinj ν μ hne
  let D := (R.q * R.p) * ∏ i, s i
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos R.qpos R.ppos)
    (Finset.prod_pos (fun i _ => hs i))
  filter_upwards [candidates R D m] with M hM
  intro v hv
  let w := m * tick R M m
  have hw0 : 0 < w := Nat.mul_pos hm (tick_pos R M m)
  let d := fun j => w / tick R M j
  let c := coeff R E s ν μ M w
  have hd (j : ℕ) (_ : j < M) (hj : c j ≠ 0) : d j * tick R M j = w := by
    by_cases hj' : tick R M j ∣ w
    · exact Nat.div_mul_cancel hj'
    · exact False.elim (hj (by simp only [c,coeff,ite_eq_right hj']))
  have hc : ∃ j, j < M ∧ c j ≠ 0 := by
    refine ⟨m,hM.1,?_⟩
    have hwt : tick R M m ∣ w := dvd_mul_left _ _
    unfold c coeff
    rw [ite_eq_left hwt, show w / tick R M m = m from Nat.mul_div_cancel m (tick_pos R M m)]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (tick_pos R M m).ne') hw
  have hv' : ∀ j, 1 ≤ v j := fun j => le_trans (by decide) (hv j)
  obtain ⟨φ,hφ⟩ := detect R hw0 d v hv' c hd hc
  obtain ⟨n,hn,hne'⟩ := power_test ha ha1
    (Finset.range M ×ˢ (Finset.univ : Finset (Fin 3)))
    (fun x => triExp (d x.1) (v x.1) x.2)
    (fun x => triCoeff (c x.1) x.2) φ hD hφ
  have hn' : n < M*3 := by
    simpa only [Finset.card_product,Finset.card_range,Finset.card_univ,Fintype.card_fin] using hn
  let p := D*n+1
  have hpq : Nat.Coprime R.q p := twist_coprime (dvd_mul_of_dvd_left (Nat.dvd_mul_right R.q R.p) _) n
  have hpp : Nat.Coprime R.p p := twist_coprime (dvd_mul_of_dvd_left (Nat.dvd_mul_left R.p R.q) _) n
  have hp (i : ι) : Nat.Coprime (s i) p :=
    twist_coprime (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem s (Finset.mem_univ i)) (R.q*R.p)) n
  refine ⟨p*w,hM.2 n hn',exterior R hpq hM.1.le hm,?_⟩
  rw [← triple_sum R ha s ν μ M w p v hv' hpq hpp hp]
  exact hne'

end RowAI
