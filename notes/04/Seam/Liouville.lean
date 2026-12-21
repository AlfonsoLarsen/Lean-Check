module

public import Seam.Data
public import Seam.Budget

/-!
# La desigualdad final de Liouville

Para un grado D elegido antes de la ventana, el término Z de orden
t D² q vence a la altura de la evaluación en ambas variables, que es lineal en D.
-/

@[expose] public section

open Kepler.Fib Filter Height
namespace Seam
noncomputable section

variable {E : Subfield ℂ} [NumberField E]

/-- Cota inferior de Liouville, en la normalización relativa al cuerpo. -/
theorem neg_log_norm_le_height {x : E} (hx : x ≠ 0) :
    -Real.log ‖(x : ℂ)‖ ≤ logHeight₁ x := by
  have hx' : (x : ℂ) ≠ 0 := fun h => hx (Subtype.ext h)
  have h := norm_le_exp_height x⁻¹
  rw [logHeight₁_inv, Subfield.coe_inv, norm_inv] at h
  have h' := Real.log_le_log (inv_pos.mpr (norm_pos_iff.mpr hx')) h
  rwa [Real.log_exp, Real.log_inv] at h'

private lemma coefficient_bound {U : Ultrafilter ℕ} {u : ℕ → ℕ} {M N : ℕ}
    (hM : 0 < M) (hN : 0 < N)
    {p : Fin M → Fin N → ℕ → E} (hp : ∀ i j, small U u (p i j)) :
    ∀ᶠ k in (U : Filter ℕ), (∑ i, ∑ j, logHeight₁ (p i j k)) ≤ (u k : ℝ) := by
  let c : ℝ := 1 / ((M : ℝ) * N)
  have hc : 0 < c := by unfold c; positivity
  have he : ∀ᶠ k in (U : Filter ℕ), ∀ i j, logHeight₁ (p i j k) ≤ c * u k :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => hp i j c hc))
  filter_upwards [he] with k hk
  refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hk i j))).trans ?_
  simp only [Fin.sum_const, nsmul_eq_mul, c]
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  exact le_of_eq (by field_simp)

omit [NumberField E] in
private lemma eval_rep {U : Ultrafilter ℕ} {M N : ℕ} (P : Fin M → Fin N → H U E)
    (p : Fin M → Fin N → ℕ → E) (hp : ∀ i j, mk U (p i j) = P i j)
    (x y : ℕ → E) (t : ℕ) :
    evalAux P ((mk U x) ^ t) (mk U y) =
      mk U (fun k => evalAux (fun i j => p i j k) (x k ^ t) (y k)) := by
  unfold evalAux
  simp only [← hp, ← map_pow, ← map_mul, ← map_sum]
  congr 1
  funext k
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]

private lemma gain_vs_cost {n m q t D C A L : ℝ} (hn : 0 < n) (hd : 1 ≤ D)
    (hc : 0 < C) (ha : 0 ≤ A) (hl : 0 < L)
    (hm₁ : m * (t * q) ≤ n) (hm₂ : n ≤ 2 * (m * (t * q)))
    (hdg : 2 * (A + 2*C + 3) < D * L) :
    n + (D*q) * (t * (m * A)) + (D + 1) * (C*n) + n <
      m * (t * (D^2*q)) * L - n := by
  have hd0 : 0 < D := zero_lt_one.trans_le hd
  have h1 := mul_le_mul_of_nonneg_right hm₁ (show 0 ≤ D*A from mul_nonneg hd0.le ha)
  have h2 := mul_le_mul_of_nonneg_right hm₂ (show 0 ≤ D^2*L by positivity)
  have h3 := mul_lt_mul_of_pos_right hdg (mul_pos hd0 hn)
  have h4 := mul_le_mul_of_nonneg_right hd (mul_pos hc hn).le
  have h5 := mul_le_mul_of_nonneg_right hd hn.le
  linarith only [h1, h2, h3, h4, h5]

/-- At a sufficiently large index, a nonzero auxiliary value cannot
have the indicated factor of high order with a remainder of small norm. -/
private lemma barrier_at {α : E} (ha0 : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    {D n q t : ℕ} (hd : 0 < D) (hq : 0 < q) (ht : 0 < t)
    (hn : 2 * (t * q) ≤ n) {C : ℝ} (hc : 0 < C)
    (hdg : 2 * (logHeight₁ α + 2*C + 3) < (D : ℝ) * -Real.log ‖(α : ℂ)‖)
    {p : Fin (D*q) → Fin (D+1) → E} (hp : (∑ i, ∑ j, logHeight₁ (p i j)) ≤ (n : ℝ))
    (hb : auxCost E (D*q) (D+1) ≤ (n : ℝ))
    {y v : E} (hy : logHeight₁ y ≤ C * n) (hv : ‖(v : ℂ)‖ ≤ Real.exp n)
    (hz : evalAux p ((α ^ (n / (t*q))) ^ t) y = (α ^ (n / (t*q))) ^ (t * (D^2*q)) * v) :
    evalAux p ((α ^ (n / (t*q))) ^ t) y = 0 := by
  by_contra hne
  let m := n / (t*q)
  have ha : 0 < ‖(α : ℂ)‖ := norm_pos_iff.mpr fun h => ha0 (Subtype.ext h)
  have hv' : v ≠ 0 := right_ne_zero_of_mul (hz ▸ hne)
  have hnv : 0 < ‖(v : ℂ)‖ := norm_pos_iff.mpr fun h => hv' (Subtype.ext h)
  have hvlog := Real.log_le_log hnv hv
  rw [Real.log_exp] at hvlog
  have hlow := neg_log_norm_le_height hne
  have hup := aux_budget p ((α ^ m) ^ t) y
  rw [logHeight₁_pow, logHeight₁_pow] at hup
  have hupp := hup.trans (add_le_add (add_le_add (add_le_add hp le_rfl)
    (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _))) hb)
  push_cast at hupp
  rw [hz] at hlow
  change -Real.log ‖E.subtype ((α ^ m) ^ (t * (D^2*q)) * v)‖ ≤ _ at hlow
  simp only [map_mul, map_pow, Subfield.subtype_apply, norm_mul, norm_pow] at hlow
  rw [Real.log_mul (by positivity) hnv.ne', Real.log_pow, Real.log_pow] at hlow
  push_cast at hlow
  rw [← hz] at hlow
  have hm₁ : (m : ℝ) * ((t : ℝ) * q) ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n (t*q)
  have hm₂ : (n : ℝ) ≤ 2 * ((m : ℝ) * ((t : ℝ) * q)) := by
    have hrem := Nat.mod_lt n (Nat.mul_pos ht hq)
    have heq := Nat.div_add_mod n (t*q)
    rw [Nat.mul_comm (t*q)] at heq
    have h : n ≤ 2 * (m * (t*q)) := by unfold m; omega
    exact_mod_cast h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) hn
  have hd' : 1 ≤ (D : ℝ) := by exact_mod_cast hd
  have hgap := gain_vs_cost hn' hd' hc (zero_le_logHeight₁ α)
    (neg_pos.mpr (Real.log_neg ha ha1)) hm₁ hm₂ hdg
  linarith only [hlow, hupp, hvlog, hgap]

/-- El grado se elige antes del ultrafiltro y del tamaño de la ventana.
El factor de orden tD²q consume más altura de la que puede tener un
valor auxiliar no nulo. -/
theorem barrier {α : E} (ha0 : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    {u : ℕ → ℕ} (Y : ℕ → E)
    (hy : ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (Y k) ≤ C * (u k : ℝ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ {U : Ultrafilter ℕ} (g : Frame U u)
      {q t : ℕ} (_ : 0 < q) (_ : 0 < t) (P : Fin (D*q) → Fin (D+1) → H U E)
      (_ : ∀ i j, P i j ∈ R g E),
      let X := mk U (fun k => α ^ (u k / (t*q)))
      let z := evalAux P (X ^ t) (mk U Y)
      z ≠ 0 → (∃ v ∈ S g E, z = X ^ (t * (D^2*q)) * v) → False := by
  obtain ⟨C,hc,hy'⟩ := hy
  have ha : 0 < ‖(α : ℂ)‖ := norm_pos_iff.mpr fun h => ha0 (Subtype.ext h)
  have hl := neg_pos.mpr (Real.log_neg ha ha1)
  obtain ⟨D,hdg⟩ := exists_nat_gt (2 * (logHeight₁ α + 2*C + 3) / -Real.log ‖(α : ℂ)‖)
  have hd : 0 < D := Nat.cast_pos.mp (lt_trans (by positivity) hdg)
  replace hdg := (div_lt_iff₀ hl).mp hdg
  refine ⟨D, hd, ?_⟩
  intro U g q t hq ht P hP
  dsimp only
  rintro hne ⟨V,hV,hfactor⟩
  obtain ⟨v,rfl,hv⟩ := hV
  choose p hp using fun i j => rep (P i j)
  have hsmall : ∀ i j, small U u (p i j) := by
    intro i j
    rw [← mem_R g, hp]
    exact hP i j
  let x := fun k => α ^ (u k / (t*q))
  let z := fun k => evalAux (fun i j => p i j k) (x k ^ t) (Y k)
  have hrep : evalAux P (mk U x ^ t) (mk U Y) = mk U z :=
    eval_rep P p hp x Y t
  rw [hrep, ← map_pow, ← map_mul] at hfactor
  rw [hrep, ← map_zero (mk U)] at hne
  apply hne
  apply mk_eq.mpr
  have hindex : ∀ᶠ k in (U : Filter ℕ), 2 * (t*q) ≤ u k :=
    (g.mono.tendsto_atTop.eventually (eventually_ge_atTop _)).filter_mono g.up
  filter_upwards [mk_eq.mp hfactor, hindex,
    coefficient_bound (Nat.mul_pos hd hq) (Nat.succ_pos D) hsmall,
    const_bound g (auxCost E (D*q) (D+1)) zero_lt_one, hv _ zero_lt_one]
    with k hk hn hsum hb hvk
  rw [one_mul] at hb hvk
  exact barrier_at ha0 ha1 hd hq ht hn hc hdg hsum hb (hy' k) hvk hk

end
end Seam
