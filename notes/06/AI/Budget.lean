module
public import Star.GridStable

/-! Height barrier for a scale and a pair of simultaneous prefixes.
The local majorant and the comparison of heights extend Seam.Budget
and Seam.Liouville (Alfonso Diego Larsen, SeamStar, 280753c). -/

@[expose] public section
open Height Filter Seam Kepler.Moving
namespace SeamAI
noncomputable section
variable {E : Subfield ℂ} [NumberField E]

open AdmissibleAbsValues Finset Multiset in
/-- Paso local-global. En cada lugar, todos los sumandos tienen la misma
cota. Sólo en los lugares arquimedianos se paga por su número. -/
private theorem box_local_bound {K : Type} [Field K] [AdmissibleAbsValues K]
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

private theorem box_place_pow {K : Type} [Field K] (v : AbsoluteValue K ℝ) (x : K)
    {i m : ℕ} (him : i ≤ m) :
    v (x ^ i) ≤ max (v (x ^ m)) 1 := by
  rw [map_pow, map_pow]
  rcases le_total (v x) 1 with hx | hx
  · exact (pow_le_one₀ (v.nonneg _) hx).trans (le_max_right ..)
  · exact (pow_le_pow_right₀ hx him).trans (le_max_left ..)

private def boxVal {K : Type} [Field K] {M N : ℕ}
    (p : Fin M → Fin N → Fin N → K) (x y z : K) : K :=
  ∑ i, ∑ j, ∑ k, p i j k * x^i.val * y^j.val * z^k.val

private def boxCost (E : Subfield ℂ) [NumberField E] (M N : ℕ) : ℝ :=
  (totalWeight E : ℝ) * Real.log ((M : ℝ) * (N * (N : ℝ)) + 1)

private theorem box_budget {M N : ℕ} (p : Fin M → Fin N → Fin N → E) (x y z : E) :
    logHeight₁ (boxVal p x y z) ≤
      (∑ i, ∑ j, ∑ k, logHeight₁ (p i j k)) + (M : ℝ) * logHeight₁ x +
        (N : ℝ) * (logHeight₁ y + logHeight₁ z) + boxCost E M N := by
  let f := fun ij : Fin M × Fin N × Fin N =>
    p ij.1 ij.2.1 ij.2.2 * x ^ ij.1.val * y ^ ij.2.1.val * z ^ ij.2.2.val
  let c : (Fin M × Fin N × Fin N) ⊕ Unit ⊕ Bool → E :=
    Sum.elim (fun ij => p ij.1 ij.2.1 ij.2.2)
      (Sum.elim (fun _ => x ^ M) (fun t => if t then y ^ N else z ^ N))
  have hv (v : AbsoluteValue E ℝ) (i : Fin M × Fin N × Fin N) :
      v (f i) ≤ ∏ j, max (v (c j)) 1 := by
    simp only [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_bool]
    simp only [f, c, Sum.elim_inl, Sum.elim_inr, ite_true, Bool.false_eq_true, ite_false, map_mul]
    rw [mul_assoc _ (v (y ^ _)), mul_assoc]
    have h1 := Finset.le_prod_max_one (Finset.mem_univ i)
      (fun ij : Fin M × Fin N × Fin N => v (p ij.1 ij.2.1 ij.2.2))
    apply mul_le_mul h1 _ (mul_nonneg (v.nonneg _) (mul_nonneg (v.nonneg _) (v.nonneg _)))
      ((v.nonneg _).trans h1)
    apply mul_le_mul (box_place_pow _ _ i.1.isLt.le) _ (mul_nonneg (v.nonneg _) (v.nonneg _))
      ((v.nonneg _).trans (le_max_left ..))
    exact mul_le_mul (box_place_pow _ _ i.2.1.isLt.le) (box_place_pow _ _ i.2.2.isLt.le)
      (v.nonneg _) ((v.nonneg _).trans (le_max_left ..))
  have h := box_local_bound f c hv
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_bool,
    Fintype.sum_unique,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    f,c,Sum.elim_inl,Sum.elim_inr,ite_true,Bool.false_eq_true,ite_false,logHeight₁_pow] at h
  unfold boxVal boxCost
  exact h.trans (le_of_eq (by ring))

private lemma coefficient_bound {U : Ultrafilter ℕ} {u : ℕ → ℕ} {M N : ℕ}
    (hM : 0 < M) (hN : 0 < N)
    {p : Fin M → Fin N → Fin N → ℕ → E} (hp : ∀ i j t, small U u (p i j t)) :
    ∀ᶠ k in (U : Filter ℕ), (∑ i, ∑ j, ∑ t, logHeight₁ (p i j t k)) ≤ (u k : ℝ) := by
  let c : ℝ := 1 / ((M : ℝ) * N * N)
  have hc : 0 < c := by unfold c; positivity
  have he : ∀ᶠ k in (U : Filter ℕ), ∀ i j t, logHeight₁ (p i j t k) ≤ c * u k :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun t => hp i j t c hc
  filter_upwards [he] with k hk
  refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
    Finset.sum_le_sum (fun t _ => hk i j t)))).trans ?_
  simp only [Fin.sum_const, nsmul_eq_mul, c]
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  exact le_of_eq (by field_simp)

omit [NumberField E] in
private lemma eval_rep {U : Ultrafilter ℕ} {M N : ℕ} (P : Fin M → Fin N → Fin N → H U E)
    (p : Fin M → Fin N → Fin N → ℕ → E) (hp : ∀ i j t, Seam.mk U (p i j t) = P i j t)
    (x y z : ℕ → E) :
    boxVal P (Seam.mk U x) (Seam.mk U y) (Seam.mk U z) =
      Seam.mk U (fun k => boxVal (fun i j t => p i j t k) (x k) (y k) (z k)) := by
  unfold boxVal
  simp only [← hp, ← map_pow, ← map_mul, ← map_sum]
  congr 1
  funext k
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]

private lemma gain_vs_cost {n m q W D C A L : ℝ} (hn : 0 < n) (hd : 1 ≤ D)
    (ha : 0 ≤ A) (hl : 0 < L) (hw : 0 ≤ W)
    (hm₁ : m * q ≤ n) (hm₂ : n ≤ 2 * (m * q))
    (hdg : 2 * (A + C + 3) < W * L) :
    n + (D*q) * (m * A) + D * (C*n) + n <
      m * (D*W*q) * L - n := by
  have hd0 : 0 < D := zero_lt_one.trans_le hd
  have h1 := mul_le_mul_of_nonneg_right hm₁ (show 0 ≤ D*A from mul_nonneg hd0.le ha)
  have h2 := mul_le_mul_of_nonneg_right hm₂ (show 0 ≤ D*W*L by positivity)
  have h3 := mul_lt_mul_of_pos_right hdg (mul_pos hd0 hn)
  have h4 := mul_le_mul_of_nonneg_right hd hn.le
  linarith only [h1, h2, h3, h4]

private lemma barrier_at {α : E} (ha0 : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    {D n q W : ℕ} (hd : 0 < D) (hq : 0 < q)
    (hn : 2 * q ≤ n) {C : ℝ}
    (hdg : 2 * (logHeight₁ α + C + 3) < (W : ℝ) * -Real.log ‖(α : ℂ)‖)
    {p : Fin (D*q) → Fin D → Fin D → E}
    (hp : (∑ i, ∑ j, ∑ t, logHeight₁ (p i j t)) ≤ (n : ℝ))
    (hb : boxCost E (D*q) D ≤ (n : ℝ))
    {y z v : E} (hy : logHeight₁ y + logHeight₁ z ≤ C * n) (hv : ‖(v : ℂ)‖ ≤ Real.exp n)
    (hz : boxVal p (α ^ (n/q)) y z = (α ^ (n/q)) ^ (D*W*q) * v) :
    boxVal p (α ^ (n/q)) y z = 0 := by
  by_contra hne
  let m := n / q
  have ha : 0 < ‖(α : ℂ)‖ := norm_pos_iff.mpr fun h => ha0 (Subtype.ext h)
  have hv' : v ≠ 0 := right_ne_zero_of_mul (hz ▸ hne)
  have hnv : 0 < ‖(v : ℂ)‖ := norm_pos_iff.mpr fun h => hv' (Subtype.ext h)
  have hvlog := Real.log_le_log hnv hv
  rw [Real.log_exp] at hvlog
  have hlow := neg_log_norm_le_height hne
  have hup := box_budget p (α ^ m) y z
  rw [logHeight₁_pow] at hup
  have hupp := hup.trans (add_le_add (add_le_add (add_le_add hp le_rfl)
    (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _))) hb)
  push_cast at hupp
  rw [hz] at hlow
  change -Real.log ‖E.subtype ((α ^ m) ^ (D*W*q) * v)‖ ≤ _ at hlow
  simp only [map_mul, map_pow, Subfield.subtype_apply, norm_mul, norm_pow] at hlow
  rw [Real.log_mul (by positivity) hnv.ne', Real.log_pow, Real.log_pow] at hlow
  push_cast at hlow
  rw [← hz] at hlow
  have hm₁ : (m : ℝ) * q ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n q
  have hm₂ : (n : ℝ) ≤ 2 * ((m : ℝ) * q) := by
    have hrem := Nat.mod_lt n hq
    have heq := Nat.div_add_mod n q
    rw [Nat.mul_comm q] at heq
    have h : n ≤ 2 * (m * q) := by unfold m; omega
    exact_mod_cast h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) hn
  have hd' : 1 ≤ (D : ℝ) := by exact_mod_cast hd
  have hgap := gain_vs_cost hn' hd' (zero_le_logHeight₁ α)
    (neg_pos.mpr (Real.log_neg ha ha1)) (Nat.cast_nonneg W) hm₁ hm₂ hdg
  linarith only [hlow, hupp, hvlog, hgap]

/-- With D slots in each prefix variable and Dq slots in the scale, any
linear gain DW with W above the absolute threshold
forces exact vanishing in the ultraproduct. -/
theorem box_barrier_linear {α : E} (ha0 : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    {u : ℕ → ℕ} (Y Z : ℕ → E)
    (hy : ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (Y k) + logHeight₁ (Z k) ≤ C * (u k : ℝ)) :
    ∃ D₀ : ℕ, ∀ (D W q : ℕ), 0 < D → D₀ ≤ W → 0 < q →
      ∀ {U : Ultrafilter ℕ} (g : Frame U u) (P : Fin (D*q) → Fin D → Fin D → H U E)
      (_ : ∀ i j k, P i j k ∈ R g E),
      let X := scale U α u q
      let z := ∑ i, ∑ j, ∑ k, P i j k * X^i.val * (Seam.mk U Y)^j.val * (Seam.mk U Z)^k.val
      Scaled (S g E) X (D*W*q) z → z = 0 := by
  obtain ⟨C,_,hy'⟩ := hy
  have ha := norm_pos_alpha ha0
  have hl := neg_pos.mpr (Real.log_neg ha ha1)
  obtain ⟨D₀,hdg⟩ := exists_nat_gt (2 * (logHeight₁ α + C + 3) / -Real.log ‖(α : ℂ)‖)
  replace hdg := (div_lt_iff₀ hl).mp hdg
  refine ⟨D₀, ?_⟩
  intro D W q hd hw hq U g P hP
  have hgap := hdg.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) hl.le)
  dsimp only
  rintro ⟨V,hV,hfactor⟩
  obtain ⟨v,rfl,hv⟩ := hV
  choose p hp using fun i j t => rep (P i j t)
  have hsmall : ∀ i j t, small U u (p i j t) := by
    intro i j t
    rw [← mem_R g, hp]
    exact hP i j t
  let x := fun k => α ^ (u k / q)
  let z := fun k => boxVal (fun i j t => p i j t k) (x k) (Y k) (Z k)
  have hrep : boxVal P (Seam.mk U x) (Seam.mk U Y) (Seam.mk U Z) = Seam.mk U z :=
    eval_rep P p hp x Y Z
  change boxVal P (Seam.mk U x) (Seam.mk U Y) (Seam.mk U Z) =
    (Seam.mk U x) ^ (D*W*q) * Seam.mk U v at hfactor
  change boxVal P (Seam.mk U x) (Seam.mk U Y) (Seam.mk U Z) = 0
  rw [hrep, ← map_pow, ← map_mul] at hfactor
  rw [hrep, ← map_zero (Seam.mk U)]
  apply mk_eq.mpr
  have hindex : ∀ᶠ k in (U : Filter ℕ), 2 * q ≤ u k :=
    (g.mono.tendsto_atTop.eventually (eventually_ge_atTop _)).filter_mono g.up
  filter_upwards [mk_eq.mp hfactor, hindex,
    coefficient_bound (Nat.mul_pos hd hq) hd hsmall,
    const_bound g (boxCost E (D*q) D) zero_lt_one, hv _ zero_lt_one]
    with k hk hn hsum hb hvk
  rw [one_mul] at hb hvk
  exact barrier_at ha0 ha1 hd hq hn hgap hsum hb (hy' k) hvk hk

theorem box_barrier {α : E} (ha0 : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    {u : ℕ → ℕ} (Y Z : ℕ → E)
    (hy : ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (Y k) + logHeight₁ (Z k) ≤ C * (u k : ℝ)) :
    ∃ D₀ : ℕ, ∀ (D q : ℕ), D₀ ≤ D → 0 < q →
      ∀ {U : Ultrafilter ℕ} (g : Frame U u) (P : Fin (D*q) → Fin D → Fin D → H U E)
      (_ : ∀ i j k, P i j k ∈ R g E),
      let X := scale U α u q
      let z := ∑ i, ∑ j, ∑ k, P i j k * X^i.val * (Seam.mk U Y)^j.val * (Seam.mk U Z)^k.val
      Scaled (S g E) X (D*D*q) z → z = 0 := by
  obtain ⟨D₀,h⟩ := box_barrier_linear ha0 ha1 Y Z hy
  refine ⟨D₀+1, fun D q hd hq => h D D q (by omega) (by omega) hq⟩

end
end SeamAI
