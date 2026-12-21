module

public import AI.Span
public import AI.Small
import all AI.Budget

/-! Linear-height barrier and the dimension argument for a finite set of free
coordinates and one extra coordinate. We use the local height estimates and
the archimedean comparison of AI.Budget. -/

@[expose] public section
open Height Filter Seam Kepler.Moving
namespace SeamAI
noncomputable section
variable {E : Subfield ℂ} [NumberField E]
variable {ι : Type} [DecidableEq ι] [Fintype ι]

private def manyVal {K : Type} [Field K] {M N : ℕ}
    (p : Fin M → Fin N → (ι → Fin N) → K) (x y : K) (z : ι → K) : K :=
  ∑ i, ∑ j, ∑ k, p i j k * x^i.val * y^j.val * (∏ l, z l ^ (k l).val)

private def manyCost (E : Subfield ℂ) [NumberField E] (M N m : ℕ) : ℝ :=
  (totalWeight E : ℝ) * Real.log ((M : ℝ) * (N * (N : ℝ)^m) + 1)

private theorem many_budget {M N : ℕ} (p : Fin M → Fin N → (ι → Fin N) → E)
    (x y : E) (z : ι → E) :
    logHeight₁ (manyVal p x y z) ≤
      (∑ i, ∑ j, ∑ k, logHeight₁ (p i j k)) + (M : ℝ) * logHeight₁ x +
        (N : ℝ) * (logHeight₁ y + ∑ l, logHeight₁ (z l)) + manyCost E M N (Fintype.card ι) := by
  let f := fun ij : Fin M × Fin N × (ι → Fin N) =>
    p ij.1 ij.2.1 ij.2.2 * x ^ ij.1.val * y ^ ij.2.1.val * (∏ l, z l ^ (ij.2.2 l).val)
  let c : (Fin M × Fin N × (ι → Fin N)) ⊕ Unit ⊕ Unit ⊕ ι → E :=
    Sum.elim (fun ij => p ij.1 ij.2.1 ij.2.2)
      (Sum.elim (fun _ => x ^ M) (Sum.elim (fun _ => y ^ N) (fun l => z l ^ N)))
  have hv (v : AbsoluteValue E ℝ) (i : Fin M × Fin N × (ι → Fin N)) :
      v (f i) ≤ ∏ j, max (v (c j)) 1 := by
    simp only [Fintype.prod_sum_type, Fintype.prod_unique]
    simp only [f, c, Sum.elim_inl, Sum.elim_inr, map_mul, mul_assoc]
    have h1 := Finset.le_prod_max_one (Finset.mem_univ i)
      (fun ij : Fin M × Fin N × (ι → Fin N) => v (p ij.1 ij.2.1 ij.2.2))
    apply mul_le_mul h1 _ (mul_nonneg (v.nonneg _) (mul_nonneg (v.nonneg _) (v.nonneg _)))
      ((v.nonneg _).trans h1)
    apply mul_le_mul (box_place_pow _ _ i.1.isLt.le) _ (mul_nonneg (v.nonneg _) (v.nonneg _))
      ((v.nonneg _).trans (le_max_left ..))
    apply mul_le_mul (box_place_pow _ _ i.2.1.isLt.le) _ (v.nonneg _)
      ((v.nonneg _).trans (le_max_left ..))
    rw [map_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _)
      (fun l _ => box_place_pow _ _ (i.2.2 l).isLt.le)
  have h := box_local_bound f c hv
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
    f,c,Sum.elim_inl,Sum.elim_inr,logHeight₁_pow, ← Finset.mul_sum] at h
  unfold manyVal manyCost
  exact h.trans (le_of_eq (by ring))

private lemma many_coefficient_bound {U : Ultrafilter ℕ} {u : ℕ → ℕ} {M N : ℕ}
    (hM : 0 < M) (hN : 0 < N)
    {p : Fin M → Fin N → (ι → Fin N) → ℕ → E} (hp : ∀ i j t, small U u (p i j t)) :
    ∀ᶠ k in (U : Filter ℕ), (∑ i, ∑ j, ∑ t, logHeight₁ (p i j t k)) ≤ (u k : ℝ) := by
  let c : ℝ := 1 / ((M : ℝ) * N * (N : ℝ)^Fintype.card ι)
  have hc : 0 < c := by unfold c; positivity
  have he : ∀ᶠ k in (U : Filter ℕ), ∀ i j t, logHeight₁ (p i j t k) ≤ c * u k :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun t => hp i j t c hc
  filter_upwards [he] with k hk
  refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
    Finset.sum_le_sum (fun t _ => hk i j t)))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, c]
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  exact le_of_eq (by field_simp)

omit [NumberField E] in
private lemma many_eval_rep {U : Ultrafilter ℕ} {M N : ℕ}
    (P : Fin M → Fin N → (ι → Fin N) → H U E)
    (p : Fin M → Fin N → (ι → Fin N) → ℕ → E) (hp : ∀ i j t, Seam.mk U (p i j t) = P i j t)
    (x y : ℕ → E) (z : ι → ℕ → E) :
    manyVal P (Seam.mk U x) (Seam.mk U y) (fun l => Seam.mk U (z l)) =
      Seam.mk U (fun k => manyVal (fun i j t => p i j t k) (x k) (y k) (fun l => z l k)) := by
  unfold manyVal
  simp only [← hp, ← map_pow, ← map_prod, ← map_mul, ← map_sum]
  congr 1
  funext k
  simp only [Finset.sum_apply, Finset.prod_apply, Pi.mul_apply, Pi.pow_apply]

private lemma many_barrier_at {α : E} (ha0 : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    {D n q W : ℕ} (hd : 0 < D) (hq : 0 < q)
    (hn : 2 * q ≤ n) {C : ℝ}
    (hdg : 2 * (logHeight₁ α + C + 3) < (W : ℝ) * -Real.log ‖(α : ℂ)‖)
    {p : Fin (D*q) → Fin D → (ι → Fin D) → E}
    (hp : (∑ i, ∑ j, ∑ t, logHeight₁ (p i j t)) ≤ (n : ℝ))
    (hb : manyCost E (D*q) D (Fintype.card ι) ≤ (n : ℝ))
    {y v : E} {z : ι → E} (hy : logHeight₁ y + ∑ i, logHeight₁ (z i) ≤ C * n) (hv : ‖(v : ℂ)‖ ≤ Real.exp n)
    (hz : manyVal p (α ^ (n/q)) y z = (α ^ (n/q)) ^ (D*W*q) * v) :
    manyVal p (α ^ (n/q)) y z = 0 := by
  by_contra hne
  let m := n / q
  have ha : 0 < ‖(α : ℂ)‖ := norm_pos_iff.mpr fun h => ha0 (Subtype.ext h)
  have hv' : v ≠ 0 := right_ne_zero_of_mul (hz ▸ hne)
  have hnv : 0 < ‖(v : ℂ)‖ := norm_pos_iff.mpr fun h => hv' (Subtype.ext h)
  have hvlog := Real.log_le_log hnv hv
  rw [Real.log_exp] at hvlog
  have hlow := neg_log_norm_le_height hne
  have hup := many_budget p (α ^ m) y z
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
theorem many_barrier_linear {α : E} (ha0 : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    {u : ℕ → ℕ} (Y : ℕ → E) (Z : ι → ℕ → E)
    (hy : ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (Y k) + ∑ i, logHeight₁ (Z i k) ≤ C * (u k : ℝ)) :
    ∃ D₀ : ℕ, ∀ (D W q : ℕ), 0 < D → D₀ ≤ W → 0 < q →
      ∀ {U : Ultrafilter ℕ} (g : Frame U u) (P : Fin (D*q) → Fin D → (ι → Fin D) → H U E)
      (_ : ∀ i j k, P i j k ∈ R g E),
      let X := scale U α u q
      let z := ∑ i, ∑ j, ∑ k, P i j k * X^i.val * (Seam.mk U Y)^j.val * (∏ l, (Seam.mk U (Z l)) ^ (k l).val)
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
  let z := fun k => manyVal (fun i j t => p i j t k) (x k) (Y k) (fun l => Z l k)
  have hrep : manyVal P (Seam.mk U x) (Seam.mk U Y) (fun l => Seam.mk U (Z l)) = Seam.mk U z :=
    many_eval_rep P p hp x Y Z
  change manyVal P (Seam.mk U x) (Seam.mk U Y) (fun l => Seam.mk U (Z l)) =
    (Seam.mk U x) ^ (D*W*q) * Seam.mk U v at hfactor
  change manyVal P (Seam.mk U x) (Seam.mk U Y) (fun l => Seam.mk U (Z l)) = 0
  rw [hrep, ← map_pow, ← map_mul] at hfactor
  rw [hrep, ← map_zero (Seam.mk U)]
  apply mk_eq.mpr
  have hindex : ∀ᶠ k in (U : Filter ℕ), 2 * q ≤ u k :=
    (g.mono.tendsto_atTop.eventually (eventually_ge_atTop _)).filter_mono g.up
  filter_upwards [mk_eq.mp hfactor, hindex,
    many_coefficient_bound (Nat.mul_pos hd hq) hd hsmall,
    const_bound g (manyCost E (D*q) D (Fintype.card ι)) zero_lt_one, hv _ zero_lt_one]
    with k hk hn hsum hb hvk
  rw [one_mul] at hb hvk
  exact many_barrier_at ha0 ha1 hd hq hn hgap hsum hb (hy' k) hvk hk

theorem many_compression {α : E} (ha0 : α ≠ 0) (ha1 : ‖(α : ℂ)‖ < 1)
    {u : ℕ → ℕ} (Y : ℕ → E) (Z : ι → ℕ → E)
    (hy : ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (Y k) + ∑ i, logHeight₁ (Z i k) ≤ C * (u k : ℝ)) :
    ∃ W : ℕ, 0 < W ∧ ∀ (D q : ℕ), 0 < D → 0 < q →
      ∀ {U : Ultrafilter ℕ} (g : Frame U u) {κ : Type} [Fintype κ] (f : κ → H U E),
      (∀ i, f i ∈ S g E) → W * Fintype.card κ < D * D ^ Fintype.card ι →
      (∀ (j : Fin D) (k : ι → Fin D),
        JetSpan (subK g E) (S g E) (scale U α u q) (D*W*q) f
          ((Seam.mk U Y)^j.val * (∏ l, (Seam.mk U (Z l)) ^ (k l).val))) →
      ∃ c : Fin (D*q) → Fin D → (ι → Fin D) → subK g E,
      (∃ i j k, c i j k ≠ 0) ∧
      (∑ i, ∑ j, ∑ k, (c i j k : H U E) * (scale U α u q)^i.val *
        (Seam.mk U Y)^j.val * (∏ l, (Seam.mk U (Z l)) ^ (k l).val)) = 0 := by
  obtain ⟨W,hW⟩ := many_barrier_linear ha0 ha1 Y Z hy
  refine ⟨W+1,Nat.succ_pos _,?_⟩
  intro D q hD hq U g κ _ f hf hcard happ
  have hBS : (subK g E).toSubring ≤ S g E := R_le_S g
  let I := Fin (D*q) × Fin D × (ι → Fin D)
  let X := scale U α u q
  let v : I → H U E := fun t => X^t.1.val*((Seam.mk U Y)^t.2.1.val*(∏ l, (Seam.mk U (Z l)) ^ (t.2.2 l).val))
  have hv : ∀ t, JetSpan (subK g E) (S g E) X (D*(W+1)*q) f (v t) :=
    fun t => (happ t.2.1 t.2.2).shift hBS (scale_S g ha1 _) hf t.1.val
  have hc : D*(W+1)*q*Fintype.card κ < Fintype.card I := by
    simp only [I, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    convert Nat.mul_lt_mul_of_pos_left hcard (Nat.mul_pos hD hq) using 1
    ring
  obtain ⟨a,⟨⟨i,j,k⟩,hne⟩,he⟩ := JetSpan.aux hBS hv hc
  refine ⟨fun i j k => a (i,j,k),⟨i,j,k,hne⟩,?_⟩
  apply hW D (W+1) q hD (Nat.le_succ _) hq g
    (fun i j k => (a (i,j,k) : H U E)) (fun i j k => (a (i,j,k)).property)
  simpa only [I, Fintype.sum_prod_type, v, X, Subfield.smul_def, smul_eq_mul, mul_assoc]
    using he

end
end SeamAI
