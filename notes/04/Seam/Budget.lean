module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.NumberTheory.Height.MvPolynomial
public import V2.Plan
public import Kepler.Clear

/-!
# Alturas de las colas y de las evaluaciones auxiliares

Usamos la altura logarítmica relativa al cuerpo de números fijo. Las
multiplicidades de todas las inmersiones ya están en esta normalización.
-/

@[expose] public section

open Height Filter Topology

namespace Seam

variable {E : Subfield ℂ} [NumberField E]

/-- La inmersión elegida aporta uno de los factores de la altura. -/
theorem norm_le_exp_height (x : E) : ‖(x : ℂ)‖ ≤ Real.exp (logHeight₁ x) := by
  let v := NumberField.InfinitePlace.mk E.subtype
  rw [logHeight₁_eq_log_mulHeight₁, Real.exp_log (mulHeight₁_pos _), NumberField.mulHeight₁_eq]
  change v x ≤ _
  have h (w : NumberField.InfinitePlace E) : 1 ≤ max (w x) 1 ^ w.mult :=
    one_le_pow₀ (le_max_right ..)
  refine (le_max_left (v x) 1).trans ?_
  refine (le_self_pow₀ (le_max_right ..) v.mult_ne_zero).trans ?_
  have hh := Finset.le_prod_max_one (Finset.mem_univ v)
    (fun w : NumberField.InfinitePlace E => max (w x) 1 ^ w.mult)
  simp only [max_eq_left (h _)] at hh
  refine hh.trans ?_
  exact le_mul_of_one_le_right (zero_le_one.trans (Finset.one_le_prod₀ fun w _ => h w))
    (one_le_finprod fun _ => le_max_right ..)

/-- Una evaluación polinómica fija tiene costo lineal en el exponente. -/
private theorem poly_budget (P : Polynomial E) (α : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      logHeight₁ (P.eval (α ^ n)) ≤ C * (n : ℝ) := by
  let R := Finset.range (P.natDegree + 1)
  let B := fun i : ℕ => logHeight₁ (P.coeff i) + (i : ℝ) * logHeight₁ α
  let T := (totalWeight E : ℝ) * Real.log R.card
  have ht : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hb : 0 ≤ ∑ i ∈ R, B i := Finset.sum_nonneg fun i _ =>
    add_nonneg (zero_le_logHeight₁ _) (mul_nonneg (Nat.cast_nonneg _) (zero_le_logHeight₁ _))
  refine ⟨T + ∑ i ∈ R, B i, add_nonneg ht hb, fun n hn => ?_⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Polynomial.eval_eq_sum_range, add_mul, Finset.sum_mul]
  refine (logHeight₁_sum_le R (fun i => P.coeff i * (α ^ n) ^ i)).trans
    (add_le_add (le_mul_of_one_le_right ht h1) (Finset.sum_le_sum fun i _ => ?_))
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_pow, logHeight₁_pow]
  dsimp [B]
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (zero_le_logHeight₁ _) h1) (by ring_nf; exact le_rfl)

/-- Para controlar una cola basta que el costo de cada término sea
lineal en su índice. El cuerpo es el mismo para todas las evaluaciones. -/
theorem prefix_budget_of_bound (s : E) (f : ℕ → E) {u : ℕ → ℕ}
    {T : ℝ} (hT : 0 ≤ T) (hf : ∀ i, logHeight₁ (f i) ≤ T * u i)
    (hu : StrictMono u) (hpos : ∀ i, 0 < u i) {r : ℝ} (hr : 1 < r)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k,
      logHeight₁ (s - ∑ i ∈ Finset.range k, f i) ≤ C * (u k : ℝ) := by
  obtain ⟨U, ht⟩ := Kepler.Plan.masa_prefijo hpos hr hlim
  let w := (totalWeight E : ℝ)
  let a := w * Real.log 2 + logHeight₁ s
  have hw : 0 ≤ w := Nat.cast_nonneg _
  have ha : 0 ≤ a := add_nonneg (mul_nonneg hw (Real.log_nonneg one_le_two))
    (zero_le_logHeight₁ _)
  have hac : 0 < a + 1 := by linarith
  refine ⟨a + 1 + (w + T * U), add_pos_of_pos_of_nonneg hac
    (add_nonneg hw (mul_nonneg hT (Nat.cast_nonneg _))), fun k => ?_⟩
  have hk : (1 : ℝ) ≤ u k := by exact_mod_cast hpos k
  have hlog : Real.log ((Finset.range k).card : ℝ) ≤ u k := by
    rw [Finset.card_range]
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hu.le_apply)
  rw [add_mul]
  refine (logHeight₁_sub_le _ _).trans (add_le_add
    ((le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right hac.le hk)) ?_)
  refine (logHeight₁_sum_le (Finset.range k) f).trans ?_
  rw [add_mul, mul_assoc T]
  refine add_le_add (mul_le_mul_of_nonneg_left hlog hw) ?_
  refine (Finset.sum_le_sum (s := Finset.range k) (fun i _ => hf i)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht k) hT

/-- El costo de toda la suma retirada queda acotado por un múltiplo del
índice actual, incluso para denominadores no mónicos. -/
theorem prefix_budget (P Q : Polynomial E) (α s : E) {u : ℕ → ℕ}
    (hu : StrictMono u) (hpos : ∀ i, 0 < u i) {r : ℝ} (hr : 1 < r)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k,
      logHeight₁ (s - ∑ i ∈ Finset.range k, P.eval (α ^ u i) / Q.eval (α ^ u i)) ≤
        C * (u k : ℝ) := by
  obtain ⟨A, hA, hp⟩ := poly_budget P α
  obtain ⟨B, hB, hq⟩ := poly_budget Q α
  let f := fun i => P.eval (α ^ u i) / Q.eval (α ^ u i)
  have hi (i : ℕ) : logHeight₁ (f i) ≤ (A + B) * u i := by
    unfold f
    rw [div_eq_mul_inv, add_mul]
    refine (logHeight₁_mul_le _ _).trans ?_
    rw [logHeight₁_inv]
    exact add_le_add (hp _ (hpos _)) (hq _ (hpos _))
  exact prefix_budget_of_bound s f (add_nonneg hA hB) hi hu hpos hr hlim

/-- Variante para las máscaras de Binet con signo variable. -/
theorem prefix_budget_sign (α s : E) (z : ℕ → E) (hz : ∀ k, z k = 1 ∨ z k = -1)
    {u : ℕ → ℕ}
    (hu : StrictMono u) (hpos : ∀ i, 0 < u i) {r : ℝ} (hr : 1 < r)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k,
      logHeight₁ (s - ∑ i ∈ Finset.range k,
        α ^ u i / (1 - z i * (α ^ u i) ^ 2)) ≤ C * (u k : ℝ) := by
  let w := (totalWeight E : ℝ) * Real.log 2
  have hw : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  refine prefix_budget_of_bound s _ (T := w + 3 * logHeight₁ α)
    (add_nonneg hw (mul_nonneg (by norm_num) (zero_le_logHeight₁ _))) ?_ hu hpos hr hlim
  intro i
  have hzi : logHeight₁ (z i) = 0 := by rcases hz i with h|h <;> simp [h]
  have hwi : w ≤ w * u i :=
    le_mul_of_one_le_right hw (by exact_mod_cast hpos i)
  rw [div_eq_mul_inv]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  have hden := (logHeight₁_sub_le (1 : E) (z i * (α ^ u i) ^ 2)).trans
    (add_le_add le_rfl (logHeight₁_mul_le _ _))
  rw [logHeight₁_one, hzi, zero_add, add_zero, logHeight₁_pow, logHeight₁_pow] at hden
  rw [logHeight₁_pow]
  unfold w at *
  push_cast at hden
  linarith only [hwi, hden]

open AdmissibleAbsValues Finset Multiset in
/-- Paso local-global. En cada lugar, todos los sumandos tienen la misma
cota. Sólo en los lugares arquimedianos se paga por su número. -/
private theorem common_local_bound {K : Type} [Field K] [AdmissibleAbsValues K]
    {ι β : Type} [Fintype ι] [Fintype β] (z : ι → K) (c : β → K)
    (hv : ∀ (v : AbsoluteValue K ℝ) (i : ι), v (z i) ≤ ∏ j, max (v (c j)) 1) :
    logHeight₁ (∑ i, z i) ≤ (totalWeight K : ℝ) * Real.log ((Fintype.card ι : ℝ) + 1) +
      ∑ j, logHeight₁ (c j) := by
  have hb (v : AbsoluteValue K ℝ) : 1 ≤ ∏ j, max (v (c j)) 1 :=
    Finset.one_le_prod₀ fun _ _ => le_max_right ..
  have ha (v : AbsoluteValue K ℝ) :
      max (v (∑ i, z i)) 1 ≤ ((Fintype.card ι : ℝ) + 1) * ∏ j, max (v (c j)) 1 := by
    rw [add_mul, one_mul]
    refine max_le ((v.sum_le _ z).trans ?_) ((hb v).trans ?_)
    · refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hv v i)).trans ?_
      rw [Finset.card_univ, nsmul_eq_mul]
      exact le_add_of_nonneg_right (zero_le_one.trans (hb v))
    · exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hb v)))
  have hn (v : AbsoluteValue K ℝ) (hnv : IsNonarchimedean v) :
      max (v (∑ i, z i)) 1 ≤ ∏ j, max (v (c j)) 1 := by
    refine max_le ?_ (hb v)
    rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with he|he
    · rw [he, sum_empty, v.map_zero]
      exact zero_le_one.trans (hb v)
    · exact (hnv.apply_sum_le_sup he).trans (Finset.sup'_le _ _ (fun i _ => hv v i))
  have supp (x : K) : Function.HasFiniteMulSupport
      (fun v : nonarchAbsVal => max (v.val x) 1) := by
    rcases eq_or_ne x 0 with rfl | hx
    · simpa using (Function.hasFiniteMulSupport_one (α := ↥(nonarchAbsVal (K := K))) (M := ℝ))
    · exact Function.HasFiniteMulSupport.max (hasFiniteMulSupport hx) Function.hasFiniteMulSupport_one
  have suppc := Function.HasFiniteMulSupport.prod (fun j => supp (c j)) Finset.univ
  have hmul : mulHeight₁ (∑ i, z i) ≤
      ((Fintype.card ι : ℝ) + 1) ^ totalWeight K * ∏ j, mulHeight₁ (c j) := by
    simp only [mulHeight₁_eq, totalWeight]
    rw [Finset.prod_mul_distrib, ← prod_replicate, ← Multiset.map_const, ← finprod_prod_comm _ _ (fun j _ => supp (c j)),
      ← prod_map_prod, ← mul_assoc, ← prod_map_mul]
    simp only [Function.const_apply]
    gcongr
    · exact finprod_nonneg fun _ => by positivity
    · exact prod_map_nonneg fun _ _ => by positivity
    · exact prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity) fun v _ => ha v
    · exact finprod_le_finprod₀ (supp _) (fun _ => by positivity) suppc
        fun v => hn _ (isNonarchimedean _ v.prop)
  have hl := Real.log_le_log (mulHeight₁_pos _) hmul
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_prod (fun _ _ => mulHeight₁_ne_zero _)] at hl
  exact hl

private theorem bound_place_pow {K : Type} [Field K] (v : AbsoluteValue K ℝ) (x : K)
    {i m : ℕ} (him : i ≤ m) :
    v (x ^ i) ≤ max (v (x ^ m)) 1 := by
  rw [map_pow, map_pow]
  rcases le_total (v x) 1 with hx | hx
  · exact (pow_le_one₀ (v.nonneg _) hx).trans (le_max_right ..)
  · exact (pow_le_pow_right₀ hx him).trans (le_max_left ..)

/-- El costo aditivo de evaluar un rectángulo de coeficientes. -/
noncomputable def auxCost (E : Subfield ℂ) [NumberField E] (M N : ℕ) : ℝ :=
  (totalWeight E : ℝ) * Real.log ((M : ℝ) * N + 1)

/-- La altura de cada argumento se paga una sola vez por grado. -/
theorem aux_budget {M N : ℕ} (p : Fin M → Fin N → E) (x y : E) :
    logHeight₁ (Kepler.Fib.evalAux p x y) ≤
      (∑ i, ∑ j, logHeight₁ (p i j)) + (M : ℝ) * logHeight₁ x +
        (N : ℝ) * logHeight₁ y + auxCost E M N := by
  let z := fun ij : Fin M × Fin N => p ij.1 ij.2 * x ^ ij.1.val * y ^ ij.2.val
  let c : (Fin M × Fin N) ⊕ Bool → E := Sum.elim (fun ij => p ij.1 ij.2)
    (fun t => if t then x ^ M else y ^ N)
  have hv (v : AbsoluteValue E ℝ) (i : Fin M × Fin N) :
      v (z i) ≤ ∏ j, max (v (c j)) 1 := by
    rw [Fintype.prod_sum_type, Fintype.prod_bool]
    simp only [z, c, Sum.elim_inl, Sum.elim_inr, ite_true, Bool.false_eq_true, ite_false, map_mul]
    rw [mul_assoc]
    have h1 := Finset.le_prod_max_one (Finset.mem_univ i)
      (fun ij : Fin M × Fin N => v (p ij.1 ij.2))
    refine mul_le_mul h1 ?_ (mul_nonneg (v.nonneg _) (v.nonneg _))
      ((v.nonneg _).trans h1)
    exact mul_le_mul (bound_place_pow _ _ i.1.isLt.le) (bound_place_pow _ _ i.2.isLt.le)
      (v.nonneg _) ((v.nonneg _).trans (le_max_left ..))
  have h := common_local_bound z c hv
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at h
  simp only [c, z, Sum.elim_inl, Sum.elim_inr, ite_true, Bool.false_eq_true, ite_false, logHeight₁_pow] at h
  unfold Kepler.Fib.evalAux auxCost
  exact h.trans (le_of_eq (by ring))

end Seam
