module

public import AI.Span
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.MvPolynomial.Eval

/-! Graded lexicographic reduction of a single relation in a finite family.
The union of the coordinate strips has size O(d^(m-1)) for a fixed relation. -/

@[expose] public section

namespace SeamAI
open MvPolynomial Kepler.Moving
noncomputable section

variable {K : Type} [Field K] {B : Subfield K} {S : Subring K} {X : K} {N : ℕ}
  {ι : Type} [Fintype ι] {z : ι → K}

private lemma man_eval (z : ι → K) (F : MvPolynomial ι B) :
    aeval z F = ∑ p ∈ F.support, (F.coeff p : K) * ∏ i, z i ^ p i := by
  calc
    _ = aeval z (∑ p ∈ F.support, monomial p (F.coeff p)) := congrArg _ (as_sum F)
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      rfl

private lemma man_deg (p : ι →₀ ℕ) (i : ι) : p i ≤ p.degree := by
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (f := fun j => p j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

omit [Fintype ι] in
private lemma man_deg_support {F : MvPolynomial ι B} {p : ι →₀ ℕ} (h : p ∈ F.support) :
    p.degree ≤ F.totalDegree := by
  exact le_totalDegree h

private abbrev ManStrip (ι : Type) (D d : ℕ) :=
  Σ i : ι, Fin D × ({j : ι // j ≠ i} → Fin (d+1))

private def man_exp [DecidableEq ι] {D d : ℕ} (u : ManStrip ι D d) (j : ι) : ℕ :=
  if hj : j = u.1 then u.2.1.val else (u.2.2 ⟨j,hj⟩).val

private lemma man_card [DecidableEq ι] (D d : ℕ) :
    Fintype.card (ManStrip ι D d) = Fintype.card ι * D * (d+1)^(Fintype.card ι - 1) := by
  have hcard (i : ι) : Fintype.card {j : ι // j ≠ i} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl (fun j => j = i)]
    simp
  simp only [ManStrip, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    hcard, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]

private lemma man_index [DecidableEq ι] {D d : ℕ} (p : ι →₀ ℕ) (hp : p.degree ≤ d)
    (i : ι) (hi : p i < D) :
    ∃ u : ManStrip ι D d, (fun j => p j) = man_exp u := by
  refine ⟨⟨i,⟨p i,hi⟩,fun j => ⟨p j.val, Nat.lt_succ_of_le ((man_deg p j.val).trans hp)⟩⟩,?_⟩
  funext j
  by_cases h : j = i
  · subst j; simp [man_exp]
  · simp [man_exp,h]

private lemma man_reduce_ord [LinearOrder ι]
    (hBS : B.toSubring ≤ S) (hN : 0 < N) (hz : ∀ i, z i ∈ S)
    (F : MvPolynomial ι B) (hF : F ≠ 0) (hsmall : Scaled S X N (aeval z F)) (d : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (f : κ → K),
      Fintype.card κ ≤ Fintype.card ι * F.totalDegree * (d+1)^(Fintype.card ι - 1) ∧
      (∀ i, f i ∈ S) ∧ ∀ p : ι → ℕ, (∑ i, p i) ≤ d → JetSpan B S X N f (∏ i, z i ^ p i) := by
  let f : ManStrip ι F.totalDegree d → K := fun a => ∏ i, z i ^ man_exp a i
  refine ⟨_, inferInstance, f, (man_card _ _).le, ?_, ?_⟩
  · exact fun a => S.prod_mem fun i _ => S.pow_mem (hz i) _
  obtain ⟨m,hm,hmx⟩ := F.support.exists_max_image toDegLex (support_nonempty.mpr hF)
  have hdeg := man_deg_support hm
  let P := fun u : DegLex (ι →₀ ℕ) => (ofDegLex u).degree ≤ d →
    JetSpan B S X N f (∏ i, z i ^ (ofDegLex u) i)
  have all : ∀ u, P u := by
    intro u
    apply wellFounded_lt.induction (C := P) u
    intro v ih hv
    let p := ofDegLex v
    change p.degree ≤ d at hv
    change JetSpan B S X N f (∏ i, z i ^ p i)
    by_cases hlow : ∃ i, p i < m i
    · obtain ⟨i,hi⟩ := hlow
      obtain ⟨a,ha⟩ := man_index p hv i (hi.trans_le ((man_deg m i).trans hdeg))
      convert (JetSpan.gen (B := B) (S := S) (X := X) (g := f) a hN) using 1
      apply Finset.prod_congr rfl
      intro j _
      rw [show p j = man_exp a j from congrFun ha j]
    have hmp : m ≤ p := by
      intro i
      exact le_of_not_gt (fun hi => hlow ⟨i,hi⟩)
    let a := p - m
    have hap : a + m = p := tsub_add_cancel_of_le hmp
    let r := fun n : ι →₀ ℕ => (F.coeff n : K) * ∏ i, z i ^ (a+n) i
    have hsum : JetSpan B S X N f (∑ n ∈ F.support, r n) := by
      apply JetSpan.of_scaled
      have h0 := scMul hsmall (S.prod_mem (t := Finset.univ)
        (f := fun i => z i ^ a i) (fun i _ => S.pow_mem (hz i) _))
      rw [man_eval, Finset.sum_mul] at h0
      convert h0 using 1
      apply Finset.sum_congr rfl
      intro n _
      simp only [r,add_apply,pow_add,Finset.prod_mul_distrib]
      ring
    have hrest : JetSpan B S X N f (∑ n ∈ F.support.erase m, r n) := by
      apply JetSpan.sum
      intro n hn
      obtain ⟨hne,hn'⟩ := Finset.mem_erase.mp hn
      have hlt : toDegLex n < toDegLex m :=
        lt_of_le_of_ne (hmx n hn') (fun h => hne (toDegLex_injective h))
      have hlt' : toDegLex (a+n) < v := by
        have h := add_lt_add_right hlt (toDegLex a)
        rw [← toDegLex_add, ← toDegLex_add, hap] at h
        exact h
      have hdeg' : (a+n).degree ≤ d :=
        (Finsupp.DegLex.monotone_degree hlt'.le).trans hv
      exact (ih _ hlt' hdeg').coe_mul hBS (F.coeff n).property
    rw [← Finset.add_sum_erase _ _ hm] at hsum
    have hlead := hsum.sub hrest
    rw [add_sub_cancel_right] at hlead
    have hh := hlead.coe_mul hBS (B.inv_mem (F.coeff m).property)
    have hnz : (F.coeff m : K) ≠ 0 := fun heq => (mem_support_iff.mp hm) (Subtype.ext heq)
    unfold r at hh
    rw [inv_mul_cancel_left₀ hnz, hap] at hh
    exact hh
  intro p hp
  let p' : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm p
  have he : ∀ i, p' i = p i := fun i => congrFun (Finsupp.equivFunOnFinite.apply_symm_apply p) i
  have hdeg' : p'.degree ≤ d := by simpa only [Finsupp.degree_eq_sum, he] using hp
  simpa only [ofDegLex_toDegLex,he] using all (toDegLex p') hdeg'

/-- One small relation cuts down the number of generators by one power of d. -/
theorem many_reduce [DecidableEq ι]
    (hBS : B.toSubring ≤ S) (_hX : X ∈ S) (hN : 0 < N) (hz : ∀ i, z i ∈ S)
    (F : MvPolynomial ι B) (hF : F ≠ 0) (hsmall : Scaled S X N (aeval z F)) (d : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (f : κ → K),
      Fintype.card κ ≤ Fintype.card ι * F.totalDegree * (d+1)^(Fintype.card ι - 1) ∧
      (∀ i, f i ∈ S) ∧ ∀ p : ι → ℕ, (∑ i, p i) ≤ d → JetSpan B S X N f (∏ i, z i ^ p i) := by
  let _ := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  exact man_reduce_ord hBS hN hz F hF hsmall d

end
end SeamAI
