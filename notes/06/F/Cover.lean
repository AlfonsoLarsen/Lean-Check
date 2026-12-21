module
public import Mathlib

/-!
A covering system obstructs any generalization from normalized exponents
to arbitrary geometric sequences. Six distinct bases suffice, and all
coefficients can be chosen from {1,2}.
-/

@[expose] public section

open Filter Topology

namespace Fred.Cover

def period : Fin 5 → ℕ := ![2,3,4,6,12]
def offset : Fin 5 → ℕ := ![0,0,1,5,7]

def mult (k : ℕ) : ℕ :=
  ∑ i : Fin 5, if k % period i = offset i then 1 else 0

theorem bounds (k : ℕ) : 1 ≤ mult k ∧ mult k ≤ 2 := by
  have hd : ∀ i, period i ∣ 12 := by decide
  have he : mult (k%12) = mult k :=
    Finset.sum_congr rfl fun i _ => by rw [Nat.mod_mod_of_dvd k (hd i)]
  rw [← he]
  exact (show ∀ a : Fin 12, 1 ≤ mult a.val ∧ mult a.val ≤ 2 by decide)
    ⟨k%12,Nat.mod_lt k (by decide)⟩

abbrev Index := Option (Fin 5)

def base : Index → ℕ
  | none => 2
  | some i => 2 ^ period i

def powIndex : Index → ℕ → ℕ
  | none, k => 2 ^ k
  | some i, k => 2 ^ (offset i + period i * k)

def weight : Index → ℕ → ℕ
  | none, k => mult k
  | some _, _ => 1

theorem weight_bounds (i : Index) (k : ℕ) : 1 ≤ weight i k ∧ weight i k ≤ 2 := by
  cases i
  · exact bounds k
  · simp [weight]

theorem base_lower : ∀ i, 2 ≤ base i := by decide
theorem distinct : Function.Injective base := by decide

theorem powIndex_pos (i : Index) (k : ℕ) : 0 < powIndex i k := by
  cases i <;> simp only [powIndex] <;> positivity

theorem ratio (i : Index) (k : ℕ) : powIndex i (k+1) = powIndex i k * base i := by
  cases i
  · exact pow_succ 2 k
  · simp only [powIndex,base,Nat.mul_succ,←add_assoc,pow_add]

theorem increasing (i : Index) : StrictMono (powIndex i) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [ratio]
  exact lt_mul_of_one_lt_right (powIndex_pos i k) (base_lower i)

theorem ratio_limit (i : Index) :
    Tendsto (fun k => (powIndex i (k+1) : ℝ) / powIndex i k) atTop (𝓝 (base i : ℝ)) := by
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
  have hk : (powIndex i k : ℝ) ≠ 0 := by exact_mod_cast (powIndex_pos i k).ne'
  dsimp only
  rw [ratio, Nat.cast_mul, mul_comm, mul_div_cancel_right₀ _ hk]

noncomputable def S (α : ℂ) (i : Index) : ℂ :=
  ∑' k, (weight i k : ℂ) * α ^ powIndex i k

noncomputable def pick (α : ℂ) (i : Fin 5) (k : ℕ) : ℂ :=
  if k % period i = offset i then α ^ (2 ^ k) else 0

theorem summable_pick {α : ℂ} (h : ‖α‖ < 1) (i : Fin 5) : Summable (pick α i) := by
  have ht : Summable (fun k : ℕ => α ^ (2 ^ k)) :=
    (summable_geometric_of_norm_lt_one h).comp_injective
      (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective
  have hfun : pick α i = Set.indicator {k | k % period i = offset i}
      (fun k : ℕ => α ^ (2 ^ k)) := by
    funext k
    simp [pick,Set.indicator_apply]
  rw [hfun]
  exact ht.indicator _

theorem split_pick (α : ℂ) (i : Fin 5) : (∑' k, pick α i k) = S α (some i) := by
  let g := fun h => offset i + period i * h
  have hlt := (show ∀ j, offset j < period j by decide) i
  have hpos : 0 < period i := by omega
  have hinj : Function.Injective g := fun x y he => Nat.mul_left_cancel hpos (Nat.add_left_cancel he)
  have hs : Function.support (pick α i) ⊆ Set.range g := by
    intro k hk
    have hk' : k % period i = offset i := by
      by_contra hne
      exact hk (by simp [pick,hne])
    exact ⟨k/period i, by dsimp [g]; rw [← hk']; exact Nat.mod_add_div _ _⟩
  rw [← hinj.tsum_eq hs]
  exact tsum_congr fun k => by simp [pick,g,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt,weight,powIndex]

theorem weighted_term (α : ℂ) (k : ℕ) :
    (mult k : ℂ) * α ^ (2 ^ k) = ∑ i, pick α i k := by
  rw [mult,Nat.cast_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases h : k % period i = offset i <;> simp [pick,h]

theorem summable_S {α : ℂ} (h : ‖α‖ < 1) (i : Index) :
    Summable (fun k => (weight i k : ℂ) * α ^ powIndex i k) := by
  cases i with
  | none =>
    simpa only [weight, powIndex, weighted_term] using
      (summable_sum (s := Finset.univ) (f := pick α) (fun i _ => summable_pick h i))
  | some i =>
    simp only [weight,Nat.cast_one,one_mul]
    exact
      (summable_geometric_of_norm_lt_one h).comp_injective (increasing (some i)).injective

theorem non_normalized (k : ℕ) :
    powIndex (some 2) k = 2 * base (some 2) ^ k := by
  change 2 ^ (1 + 4 * k) = 2 * (2 ^ 4) ^ k
  rw [pow_add,pow_one,pow_mul]

theorem relation {α : ℂ} (h : ‖α‖ < 1) : S α none = ∑ i, S α (some i) := by
  simp only [← split_pick]
  rw [← Summable.tsum_finsetSum (f := pick α) (fun i _ => summable_pick h i)]
  exact tsum_congr (weighted_term α)

theorem dependent {α : ℂ} (h : ‖α‖ < 1) :
    ¬ AlgebraicIndependent (algebraicClosure ℚ ℂ) (S α) := by
  intro ha
  let c : Index → algebraicClosure ℚ ℂ := fun i => Option.elim i (-1) (fun _ => 1)
  have hc : ∑ i, c i • S α i = 0 := by
    rw [Fintype.sum_option]
    simp [c,relation h]
  have h0 := Fintype.linearIndependent_iff.mp ha.linearIndependent c hc none
  simp [c] at h0

#print axioms weight_bounds
#print axioms distinct
#print axioms ratio_limit
#print axioms increasing
#print axioms summable_S
#print axioms non_normalized
#print axioms relation
#print axioms dependent

end Fred.Cover
