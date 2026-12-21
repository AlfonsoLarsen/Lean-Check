module

public import AI.Projection
import all AI.ManyCompression
import all AI.ManyTransfer

/-! Compression after changing the main scale by a fixed integer factor.
The factor can be chosen after the degree and block cost. -/

@[expose] public section
open Height Filter Seam Kepler.Moving SeamAI Star MvPolynomial
namespace Fred
noncomputable section

section Abstract
variable {K : Type} [Field K] {B : Subfield K} {S : Subring K}
  {X x w : K} {N d : ℕ} {κ : Type} {f : κ → K}

private lemma shifted_mem {T : Subring K} (hb : B.toSubring ≤ T) (hx : X ∈ T)
    (p : Polynomial B) : X * p.eval₂ B.subtype X ∈ T := by
  apply T.mul_mem hx
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add]; exact T.add_mem hp hq
  | monomial n a =>
    rw [Polynomial.eval₂_monomial]
    exact T.mul_mem (hb a.property) (T.pow_mem hx n)

private lemma shifted_jet (hb : B.toSubring ≤ S) (hx : X ∈ S)
    (hf : ∀ i, f i ∈ S) (p : Polynomial B) (hw : JetSpan B S X N f w) :
    JetSpan B S X N f (X * p.eval₂ B.subtype X * w) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, mul_add, add_mul]
    exact hp.add hq
  | monomial n a =>
    rw [Polynomial.eval₂_monomial]
    convert (hw.shift hb hx hf (n+1)).coe_mul hb a.property using 1
    rw [pow_succ]
    change X * ((a:K) * X ^ n) * w = (a:K) * (X ^ n * X * w)
    ring

private lemma integral_above (F L : Subfield K)
    (hle : L ≤ (algebraicClosure F K).toSubfield) (hy : IsIntegral L x) : IsIntegral F x := by
  let A := algebraicClosure F K
  have hz : IsIntegral A x := by
    obtain ⟨p,hp,he⟩ := hy
    refine ⟨p.map (Subfield.inclusion hle), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact he
  exact isIntegral_trans _ hz

variable {ι : Type} [Fintype ι] {z z' : ι → K}

private lemma shifted_return (hBS : B.toSubring ≤ S) (hX : X ∈ S)
    (hg : ∀ i, f i ∈ S)
    (hstep : ∀ i, ∃ p : Polynomial B, z' i - z i = X * p.eval₂ B.subtype X)
    (h : ∀ p : ι → ℕ, (∑ i, p i) ≤ d → JetSpan B S X N f (∏ i, z' i ^ p i)) :
    ∀ p : ι → ℕ, (∑ i, p i) ≤ d → JetSpan B S X N f (∏ i, z i ^ p i) := by
  classical
  have one (j : ι) (w : K) (hl : JetSpan B S X N f (z' j * w))
      (hw : JetSpan B S X N f w) : JetSpan B S X N f (z j * w) := by
    obtain ⟨p,hp⟩ := hstep j
    have hh := shifted_jet hBS hX hg p hw
    rw [← hp, sub_mul] at hh
    simpa using hl.sub hh
  let bump := fun (j : ι) (p : ι → ℕ) (i : ι) => p i + if i = j then 1 else 0
  have bs (j : ι) (p : ι → ℕ) : ∑ i, bump j p i = (∑ i, p i) + 1 := by
    simp [bump, Finset.sum_add_distrib]
  have bp (j : ι) (p : ι → ℕ) (z : ι → K) :
      (∏ i, z i ^ bump j p i) = (∏ i, z i ^ p i) * z j := by
    simp only [bump, pow_add, Finset.prod_mul_distrib]
    simp
  have aux (n : ℕ) (u p : ι → ℕ) (hu : (∑ i, u i) = n) (hle : n+(∑ i, p i) ≤ d) :
      JetSpan B S X N f ((∏ i, z i ^ u i) * (∏ i, z' i ^ p i)) := by
    induction n using Nat.strong_induction_on generalizing u p with
    | ind n ih =>
      by_cases h0 : ∀ i, u i = 0
      · simpa only [h0, pow_zero, Finset.prod_const_one, one_mul] using h p (by omega)
      obtain ⟨j,hj⟩ := not_forall.mp h0
      let v := fun i => u i - if i = j then 1 else 0
      have hv : u = bump j v := by
        funext i
        unfold bump v
        split <;> subst_vars <;> omega
      rw [hv, bs] at hu
      have low := ih (∑ i, v i) (by omega) v p rfl (by omega)
      have repl := ih (∑ i, v i) (by omega) v (bump j p) rfl (by rw [bs]; omega)
      rw [bp] at repl
      rw [hv, bp]
      have hz := one j _ (by convert repl using 1; ring) low
      convert hz using 1
      ring
  intro p hp
  simpa using aux _ p (fun _ => 0) rfl (by simpa)

end Abstract

variable {E : Subfield ℂ} [NumberField E] {α : E} {U : Ultrafilter ℕ}
    {u : ℕ → ℕ} {ι : Type} [DecidableEq ι] [Fintype ι]

private lemma div_height (g : Frame U u) {L : ℕ} (hL : 0 < L) :
    ∀ᶠ k in (U : Filter ℕ), (1 / (2 * (L:ℝ))) * u k ≤ ((u k / L : ℕ) : ℝ) := by
  filter_upwards [(g.mono.tendsto_atTop.eventually (eventually_ge_atTop (2*L))).filter_mono g.up]
    with k hk
  have hm : u k ≤ 2 * L * (u k / L) := by
    have := Nat.mod_lt (u k) hL
    have he := Nat.div_add_mod (u k) L
    rw [mul_assoc]
    omega
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm _ ((2:ℝ)*L)]
  exact_mod_cast hm

/-- The cost threshold W is independent of L and q. The smaller main scale
is n = ⌊u/L⌋, and ⌊n/q⌋ agrees with ⌊u/(Lq)⌋. -/
private theorem barrier (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (C : ℝ) (hC : 0 < C)
    {L D W q : ℕ} (hL : 0 < L) (hd : 0 < D) (hq : 0 < q)
    (hgap : 2 * (logHeight₁ α + 2*C + 3) < (W:ℝ) * -Real.log ‖(α:ℂ)‖)
    (Y : ℕ → E) (Z : ι → ℕ → E)
    (hy : ∀ᶠ k in (U:Filter ℕ), logHeight₁ (Y k) + ∑ i, logHeight₁ (Z i k) ≤ C * u k / L)
    (P : Fin (D*q) → Fin D → (ι → Fin D) → H U E)
    (hP : ∀ i j k, P i j k ∈ R g E) :
    let X := scale U α u (L*q)
    let z := ∑ i, ∑ j, ∑ k, P i j k * X^i.val * (Seam.mk U Y)^j.val *
      (∏ l, (Seam.mk U (Z l)) ^ (k l).val)
    Scaled (S g E) X (D*W*q) z → z = 0 := by
  dsimp only
  rintro ⟨V,hV,hfactor⟩
  obtain ⟨v,rfl,hv⟩ := hV
  choose p hp using fun i j t => rep (P i j t)
  let n := fun k => u k / L
  let e : ℝ := 1 / (2 * (L:ℝ))
  have he : 0 < e := by unfold e; positivity
  have hen : ∀ᶠ k in (U : Filter ℕ), e * (u k:ℝ) ≤ (n k:ℝ) := div_height g hL
  have hsmall : ∀ i j t, small U n (p i j t) := by
    intro i j t
    have h : small U u (p i j t) := (mem_R g).mp (hp i j t ▸ hP i j t)
    intro ε hε
    filter_upwards [hen,h (ε*e) (mul_pos hε he)] with k hk hk'
    rw [mul_assoc] at hk'
    exact hk'.trans (mul_le_mul_of_nonneg_left hk hε.le)
  let x := fun k => α ^ (u k / (L*q))
  let z := fun k => manyVal (fun i j t => p i j t k) (x k) (Y k) (fun l => Z l k)
  have hrep : manyVal P (Seam.mk U x) (Seam.mk U Y) (fun l => Seam.mk U (Z l)) = Seam.mk U z :=
    many_eval_rep P p hp x Y Z
  change manyVal P (Seam.mk U x) (Seam.mk U Y) (fun l => Seam.mk U (Z l)) =
    (Seam.mk U x) ^ (D*W*q) * Seam.mk U v at hfactor
  change manyVal P (Seam.mk U x) (Seam.mk U Y) (fun l => Seam.mk U (Z l)) = 0
  rw [hrep, ← map_pow, ← map_mul] at hfactor
  rw [hrep, ← map_zero (Seam.mk U)]
  apply mk_eq.mpr
  have hindex : ∀ᶠ k in (U : Filter ℕ), 2 * q ≤ n k := by
    filter_upwards [(g.mono.tendsto_atTop.eventually (eventually_ge_atTop (2*q*L))).filter_mono g.up] with k hk
    exact (Nat.le_div_iff_mul_le hL).mpr hk
  filter_upwards [mk_eq.mp hfactor, hindex,
    many_coefficient_bound (Nat.mul_pos hd hq) hd hsmall,
    const_bound g (manyCost E (D*q) D (Fintype.card ι)) he, hv e he, hy, hen]
    with k hk hn hsum hb hvk hyk hnk
  have hy' := hyk.trans (show C * (u k : ℝ) / L ≤ 2*C*n k by
    apply le_trans _ (mul_le_mul_of_nonneg_left hnk (show 0 ≤ 2*C by positivity))
    unfold e
    exact le_of_eq (by field_simp))
  have hv' := hvk.trans (Real.exp_le_exp.mpr hnk)
  have heq : x k = α^(n k / q) := by rw [show n k = u k / L from rfl, Nat.div_div_eq_div_mul]
  change manyVal (fun i j t => p i j t k) (x k) (Y k) (fun l => Z l k) = x k ^ (D*W*q) * v k at hk
  change manyVal (fun i j t => p i j t k) (x k) (Y k) (fun l => Z l k) = 0
  rw [heq] at hk ⊢
  exact many_barrier_at ha ha1 hd hq hn hgap hsum (hb.trans hnk) hy' hv' hk

/-- Project a residual relation onto one dependent coordinate.
Here the large integer L controls the height of the earlier prefix.
The simultaneous denominator q may be arbitrarily large and depend on L. -/
theorem compress (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (y : H U E) (z : ι → H U E)
    (hy : y ∈ S g E) (hz : ∀ i, z i ∈ S g E)
    (hf : FreeSet (subK g E) (S g E) z)
    (P : MvPolynomial (Option ι) (subK g E)) (hp : P ≠ 0)
    (hs : ∀ W : ℕ, ∀ᶠ L : ℕ in atTop, ∀ q : ℕ, 0 < q →
      Scaled (S g E) (scale U α u (L*q)) (W*q) (aeval (fun i : Option ι => i.elim y z) P))
    (hi : ∀ m : ℕ, 0 < m →
      IsIntegral (Subfield.closure ((baseSet (subK g E) z : Set (H U E)) ∪ {scale U α u 1}))
        (scale U α u m))
    (C : ℝ) (hC : 0 < C)
    (hwin : ∀ᶠ L : ℕ in atTop, ∃ (q : ℕ) (Y : ℕ → E) (Z : ι → ℕ → E), 0 < q ∧
      (∀ᶠ k in (U:Filter ℕ), logHeight₁ (Y k) + ∑ i, logHeight₁ (Z i k) ≤ C * u k / L) ∧
      (∃ p : Polynomial (subK g E), y - Seam.mk U Y =
        scale U α u (L*q) * p.eval₂ (subK g E).subtype (scale U α u (L*q))) ∧
      ∀ i, ∃ p : Polynomial (subK g E), z i - Seam.mk U (Z i) =
        scale U α u (L*q) * p.eval₂ (subK g E).subtype (scale U α u (L*q))) :
    IsIntegral (Subfield.closure ((baseSet (subK g E) z : Set (H U E)) ∪ {scale U α u 1})) y := by
  have hlog := neg_pos.mpr (Real.log_neg (norm_pos_alpha ha) ha1)
  obtain ⟨W,hgap⟩ := exists_nat_gt (2 * (logHeight₁ α + 2*C + 3) / -Real.log ‖(α : ℂ)‖)
  replace hgap := (div_lt_iff₀ hlog).mp hgap
  have hW : 0 < W := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at hgap
    linarith [zero_le_logHeight₁ α]
  let m := Fintype.card ι
  obtain ⟨D,hD,hcard⟩ := many_parameters m W P.totalDegree
  obtain ⟨L,hL,hsc,q,Y,Z,hq,hb,hY,hZ⟩ :=
    ((eventually_gt_atTop 0).and ((hs (D*W)).and hwin)).exists
  let X := scale U α u (L*q)
  let y₀ := Seam.mk U Y
  let z₀ := fun i => Seam.mk U (Z i)
  let r := fun i : Option ι => i.elim y z
  let r₀ := fun i : Option ι => i.elim y₀ z₀
  have hr : ∀ i, r i ∈ S g E := by rintro (_ | i); exact hy; exact hz i
  have hdiff : ∀ i, ∃ p : Polynomial (subK g E), r i - r₀ i =
      X * p.eval₂ (subK g E).subtype X := by
    rintro (_ | i)
    · exact hY
    · exact hZ i
  have hx := scale_S g ha1 (L*q)
  have hk : (subK g E).toSubring ≤ S g E := R_le_S g
  have hN := Nat.mul_pos (Nat.mul_pos hD hW) hq
  obtain ⟨κ,_,f,hsize,hm,hjet⟩ :=
    many_reduce hk hx hN hr P hp (hsc q hq) ((m+1)*D)
  rw [Fintype.card_option,Nat.add_sub_cancel] at hsize
  have hcount : W * Fintype.card κ < D * D ^ m :=
    lt_of_le_of_lt (Nat.mul_le_mul_left W hsize) hcard
  have hret := shifted_return hk hx hm hdiff hjet
  let I := Fin (D*q) × Fin D × (ι → Fin D)
  let v : I → H U E := fun t => X^t.1.val * (y₀^t.2.1.val * (∏ l, z₀ l ^ (t.2.2 l).val))
  have hv : ∀ t, JetSpan (subK g E) (S g E) X (D*W*q) f (v t) := by
    rintro ⟨i,j,k⟩
    obtain ⟨a,hle,hprod⟩ := option_product j k r₀
    have hh := hret a hle
    rw [hprod] at hh
    exact hh.shift hk hx hm i.val
  have hc : D*W*q*Fintype.card κ < Fintype.card I := by
    simp only [I, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    convert Nat.mul_lt_mul_of_pos_left hcount (Nat.mul_pos hD hq) using 1
    ring
  obtain ⟨a,⟨⟨i,j,k⟩,hne⟩,he⟩ := JetSpan.aux hk hv hc
  let b := fun i j k => a (i,j,k)
  have heq : (∑ i, ∑ j, ∑ k, (b i j k : H U E) * X^i.val * y₀^j.val *
      (∏ l, z₀ l ^ (k l).val)) = 0 := by
    apply barrier g ha ha1 C hC hL hD hq hgap Y Z
      hb (fun i j k => (b i j k : H U E)) (fun i j k => (b i j k).property)
    simpa only [I, Fintype.sum_prod_type, v, X, Subfield.smul_def, smul_eq_mul, mul_assoc,
      b, y₀, z₀] using he
  have hsmall (i) : z₀ i ∈ S g E := by
    obtain ⟨p,hp'⟩ := hZ i
    rw [show z₀ i = z i - X * p.eval₂ (subK g E).subtype X by
          change z₀ i = z i - (scale U α u (L*q) * p.eval₂ (subK g E).subtype (scale U α u (L*q)))
          rw [← hp', sub_sub_cancel]]
    exact (S g E).sub_mem (hz i) (shifted_mem hk hx p)
  have hfree : FreeSet (subK g E) (S g E) z₀ := by
    apply freeSet_close hk (stable_scale g ha ha1 (Nat.mul_pos hL hq)) hsmall hz _ hf
    intro i
    obtain ⟨p,hp'⟩ := hZ i
    change Scaled (S g E) X 1 (Seam.mk U (Z i) - z i)
    rw [← neg_sub, hp']
    apply scNeg
    refine ⟨p.eval₂ (subK g E).subtype X,?_,by rw [pow_one]⟩
    clear hp'
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.eval₂_add]
      exact (S g E).add_mem hp hq
    | monomial n a =>
      rw [Polynomial.eval₂_monomial]
      exact (S g E).mul_mem (hk a.property) ((S g E).pow_mem hx n)
  have hsol := many_field (M:=D*q) (D:=D) (Y:= y₀) (scale_ne ha (L*q))
    hx (scale_tiny g ha ha1 (Nat.mul_pos hL hq)) hk hsmall hfree b ⟨i,j,k,hne⟩ heq
  let F := Subfield.closure ((baseSet (subK g E) z : Set (H U E)) ∪ {scale U α u 1})
  let A := algebraicClosure F (H U E)
  have hX : X ∈ A := mem_algebraicClosure_iff.mpr (hi _ (Nat.mul_pos hL hq)).isAlgebraic
  have hh : baseSet (subK g E) z ≤ A.toSubfield := by
    intro w hw
    have hwF : w ∈ F := Subfield.subset_closure (Or.inl hw)
    exact A.algebraMap_mem (⟨w,hwF⟩:F)
  have hB : (subK g E).toSubring ≤ A.toSubfield.toSubring :=
    fun _ h => hh (Subfield.subset_closure (Or.inl h))
  have hZ₀ : baseSet (subK g E) z₀ ≤ A.toSubfield := by
    apply Subfield.closure_le.mpr
    rintro w (hw | ⟨i,rfl⟩)
    · exact hB hw
    · obtain ⟨p,hp'⟩ := hZ i
      rw [show z₀ i = z i - X * p.eval₂ (subK g E).subtype X by
            change z₀ i = z i - (scale U α u (L*q) * p.eval₂ (subK g E).subtype (scale U α u (L*q)))
            rw [← hp', sub_sub_cancel]]
      exact A.sub_mem (hh (Subfield.subset_closure (Or.inr (Set.mem_range_self i)))) (shifted_mem hB hX p)
  have hy₀ : y₀ ∈ A := by
    apply mem_algebraicClosure_iff.mpr
    apply IsIntegral.isAlgebraic
    refine integral_above F _ ?_ hsol
    apply Subfield.closure_le.mpr
    rintro w (hw | rfl)
    · exact hZ₀ hw
    · exact hX
  obtain ⟨p,hp'⟩ := hY
  have hy' : y ∈ A := by
    rw [sub_eq_iff_eq_add.mp hp']
    exact A.add_mem (shifted_mem hB hX p) hy₀
  exact (mem_algebraicClosure_iff.mp hy').isIntegral

end
#print axioms compress
end Fred
