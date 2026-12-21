module
public import Star.GridStable
public import AI.Newton
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section
open Kepler.Moving
namespace SeamAI
noncomputable section
variable {K : Type} [Field K] {B : Subfield K} {S : Subring K} {X x y z : K} {N : ℕ}
  {ι κ ρ : Type} {f : ι → K} {g : κ → K} {b : ρ → K}

def InSpanMod (B : Subfield K) (S : Subring K) (X : K) (N : ℕ) (g : κ → K) (x : K) : Prop :=
  ∃ z ∈ Submodule.span B (Set.range g), Scaled S X N (x - z)

/-- A family of representatives with fewer generators gives a nontrivial
small linear combination vanishing modulo the specified order. -/
lemma span_aux [Fintype ι] [Fintype κ] (hBS : B.toSubring ≤ S)
    (happ : ∀ i, InSpanMod B S X N g (f i))
    (hcard : Fintype.card κ < Fintype.card ι) :
    ∃ c : ι → B, (∃ i, c i ≠ 0) ∧ Scaled S X N (∑ i, c i • f i) := by
  classical
  unfold InSpanMod at happ
  choose v hv he using happ
  have hle : Submodule.span B (Set.range v) ≤ Submodule.span B (Set.range g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hv i
  have hdep : ¬ LinearIndependent B v := by
    intro h
    apply (not_le.mpr hcard)
    rw [← finrank_span_eq_card h]
    have := Module.Finite.span_of_finite B (Set.finite_range g)
    exact (Submodule.finrank_mono hle).trans (finrank_range_le_card g)
  obtain ⟨c,hc,hn⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨c,hn,?_⟩
  suffices h : Scaled S X N (∑ i, (c i • f i - c i • v i)) by
    rwa [Finset.sum_sub_distrib, hc, sub_zero] at h
  apply Finset.sum_induction _ _ (fun _ _ => scAdd) (scZero ..)
  intro i _
  rw [← smul_sub, Subfield.smul_def, smul_eq_mul, mul_comm]
  exact scMul (he i) (hBS (c i).property)

/-- An exactness barrier converts the auxiliary relation into a cardinality bound. -/
lemma span_card [Fintype ι] [Fintype κ] (hBS : B.toSubring ≤ S)
    (happ : ∀ i, InSpanMod B S X N g (f i)) (hf : LinearIndependent B f)
    (hbar : ∀ c : ι → B, Scaled S X N (∑ i, c i • f i) → (∑ i, c i • f i) = 0) :
    Fintype.card ι ≤ Fintype.card κ := by
  by_contra! hlt
  obtain ⟨c,⟨i,hi⟩,he⟩ := span_aux hBS happ hlt
  exact hi (Fintype.linearIndependent_iff.mp hf c (hbar c he) i)

namespace InSpanMod

lemma of_scaled (h : Scaled S X N x) : InSpanMod B S X N g x :=
  ⟨0, Submodule.zero_mem _, by rwa [sub_zero]⟩

lemma zero : InSpanMod B S X N g 0 := of_scaled (scZero ..)

lemma gen (i : κ) : InSpanMod B S X N g (g i) :=
  ⟨_,Submodule.subset_span (Set.mem_range_self i),by rw [sub_self]; exact scZero ..⟩

lemma trans (hx : InSpanMod B S X N g x) (he : Scaled S X N (y-x)) :
    InSpanMod B S X N g y := by
  obtain ⟨z,hz,h⟩ := hx
  exact ⟨z,hz,by simpa only [sub_add_sub_cancel] using scAdd he h⟩

lemma add (hx : InSpanMod B S X N g x) (hy : InSpanMod B S X N g y) :
    InSpanMod B S X N g (x+y) := by
  obtain ⟨u,hu,a⟩ := hx
  obtain ⟨v,hv,d⟩ := hy
  exact ⟨_, Submodule.add_mem _ hu hv, by rw [add_sub_add_comm]; exact scAdd a d⟩

lemma neg (hx : InSpanMod B S X N g x) : InSpanMod B S X N g (-x) := by
  obtain ⟨u,hu,a⟩ := hx
  exact ⟨_, Submodule.neg_mem _ hu, by rw [show -x - -u = -(x-u) by ring]; exact scNeg a⟩

lemma sub (hx : InSpanMod B S X N g x) (hy : InSpanMod B S X N g y) :
    InSpanMod B S X N g (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma smul (hx : InSpanMod B S X N g x) (hBS : B.toSubring ≤ S) (a : B) :
    InSpanMod B S X N g (a • x) := by
  obtain ⟨u,hu,e⟩ := hx
  refine ⟨_,Submodule.smul_mem _ a hu,?_⟩
  rw [← smul_sub, Subfield.smul_def, smul_eq_mul, mul_comm]
  exact scMul e (hBS a.property)

lemma lift_span (hBS : B.toSubring ≤ S) (hf : ∀ i, InSpanMod B S X N g (f i))
    (hv : x ∈ Submodule.span B (Set.range f)) : InSpanMod B S X N g x := by
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hf i
  | zero => exact zero
  | add _ _ _ _ a d => exact a.add d
  | smul a _ _ d => exact d.smul hBS a

lemma comp (hx : InSpanMod B S X N f x) (hBS : B.toSubring ≤ S)
    (hf : ∀ i, InSpanMod B S X N g (f i)) : InSpanMod B S X N g x := by
  obtain ⟨u,hu,e⟩ := hx
  exact (lift_span hBS hf hu).trans e

private lemma span_mem (hBS : B.toSubring ≤ S) (hg : ∀ i, g i ∈ S)
    (hv : x ∈ Submodule.span B (Set.range g)) : x ∈ S := by
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hg i
  | zero => exact S.zero_mem
  | add _ _ _ _ a d => exact S.add_mem a d
  | smul a _ _ d => exact S.mul_mem (hBS a.property) d

lemma mem (hx : InSpanMod B S X N g x) (hBS : B.toSubring ≤ S) (hX : X ∈ S)
    (hg : ∀ i, g i ∈ S) : x ∈ S := by
  obtain ⟨u,hu,e⟩ := hx
  simpa only [sub_add_cancel] using S.add_mem (scMem hX e) (span_mem hBS hg hu)

lemma mul (hx : InSpanMod B S X N f x) (hy : InSpanMod B S X N g y)
    (hBS : B.toSubring ≤ S) (hX : X ∈ S) (hf : ∀ i, f i ∈ S) (hg : ∀ i, g i ∈ S)
    (hfg : ∀ i j, InSpanMod B S X N b (f i*g j)) : InSpanMod B S X N b (x*y) := by
  have hys := hy.mem hBS hX hg
  obtain ⟨u,hu,a⟩ := hx
  obtain ⟨v,hv,d⟩ := hy
  have hprod : InSpanMod B S X N b (u*v) := by
    refine Submodule.span_induction₂ (p := fun i j _ _ => InSpanMod B S X N b (i*j))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hu hv
    · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      exact hfg i j
    · intro y _; rw [zero_mul]; exact zero
    · intro x _; rw [mul_zero]; exact zero
    · intro x y z _ _ _ h h'; rw [add_mul]; exact h.add h'
    · intro x y z _ _ _ h h'; rw [mul_add]; exact h.add h'
    · intro c x y _ _ h; rw [smul_mul_assoc]; exact h.smul hBS c
    · intro c x y _ _ h; rw [mul_smul_comm]; exact h.smul hBS c
  apply hprod.trans
  rw [show x*y-u*v=(x-u)*y+(y-v)*u by ring]
  exact scAdd (scMul a hys) (scMul d (span_mem hBS hf hu))
lemma mul_left (hx : InSpanMod B S X N f x) (hBS : B.toSubring ≤ S)
    (hy : y ∈ S) (hf : ∀ i, InSpanMod B S X N g (y*f i)) :
    InSpanMod B S X N g (y*x) := by
  obtain ⟨u,hu,e⟩ := hx
  have hm : InSpanMod B S X N g (y*u) := by
    clear e
    induction hu using Submodule.span_induction with
    | mem x h => obtain ⟨i,rfl⟩ := h; exact hf i
    | zero => rw [mul_zero]; exact zero
    | add _ _ _ _ h h' => rw [mul_add]; exact h.add h'
    | smul c _ _ h => rw [mul_smul_comm]; exact h.smul hBS c
  apply hm.trans
  rw [← mul_sub, mul_comm]
  exact scMul e hy
end InSpanMod

/-- A truncated jet with coefficient family g and error in X^N S. -/
def JetSpan (B : Subfield K) (S : Subring K) (X : K) (N : ℕ) (g : κ → K) (x : K) : Prop :=
  InSpanMod B S X N (fun ij : Fin N × κ => X ^ ij.1.val * g ij.2) x

namespace JetSpan

lemma of_scaled (h : Scaled S X N x) : JetSpan B S X N g x := InSpanMod.of_scaled h

lemma zero : JetSpan B S X N g 0 := InSpanMod.zero

lemma trans (hx : JetSpan B S X N g x) (he : Scaled S X N (y-x)) :
    JetSpan B S X N g y := InSpanMod.trans hx he

lemma add (hx : JetSpan B S X N g x) (hy : JetSpan B S X N g y) :
    JetSpan B S X N g (x+y) := InSpanMod.add hx hy

lemma neg (hx : JetSpan B S X N g x) : JetSpan B S X N g (-x) := InSpanMod.neg hx

lemma sub (hx : JetSpan B S X N g x) (hy : JetSpan B S X N g y) :
    JetSpan B S X N g (x-y) := InSpanMod.sub hx hy

lemma smul (hx : JetSpan B S X N g x) (hBS : B.toSubring ≤ S) (a : B) :
    JetSpan B S X N g (a • x) := InSpanMod.smul hx hBS a

lemma coe_mul (hx : JetSpan B S X N g x) (hBS : B.toSubring ≤ S) (ha : y ∈ B) :
    JetSpan B S X N g (y*x) := hx.smul hBS ⟨y,ha⟩

lemma mul_coe (hx : JetSpan B S X N g x) (hBS : B.toSubring ≤ S) (ha : y ∈ B) :
    JetSpan B S X N g (x*y) := by rw [mul_comm]; exact hx.coe_mul hBS ha

lemma const (h1 : JetSpan B S X N g 1) (hBS : B.toSubring ≤ S) (ha : x ∈ B) :
    JetSpan B S X N g x := by simpa only [mul_one] using h1.coe_mul hBS ha

lemma sum {s : Finset ι} (hf : ∀ i ∈ s, JetSpan B S X N g (f i)) :
    JetSpan B S X N g (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero hf

lemma gen (i : κ) (hN : 0 < N) : JetSpan B S X N g (g i) := by
  unfold JetSpan
  simpa only [pow_zero,one_mul] using
    (InSpanMod.gen (B := B) (S := S) (X := X) (N := N)
      (g := fun ij : Fin N × κ => X ^ ij.1.val * g ij.2) (⟨0,hN⟩,i))

lemma one (h : ∃ i, g i = 1) : JetSpan B S X N g 1 := by
  obtain ⟨i,hi⟩ := h
  by_cases hN : 0 < N
  · rw [← hi]; exact gen i hN
  · have h0 : N = 0 := by omega
    subst N
    exact of_scaled ⟨1,S.one_mem,by simp⟩

lemma Xmul (hX : X ∈ S) {i : κ} (hi : g i ∈ S) (n : ℕ) :
    JetSpan B S X N g (X^n*g i) := by
  by_cases h : n < N
  · exact InSpanMod.gen (g := fun ij : Fin N × κ => X^ij.1.val*g ij.2) (⟨n,h⟩,i)
  · exact of_scaled ((show Scaled S X n (X^n*g i) from ⟨g i,hi,rfl⟩).weaken hX (le_of_not_gt h))

lemma mem (hx : JetSpan B S X N g x) (hBS : B.toSubring ≤ S) (hX : X ∈ S)
    (hg : ∀ i, g i ∈ S) : x ∈ S :=
  InSpanMod.mem hx hBS hX (fun i => S.mul_mem (S.pow_mem hX _) (hg i.2))

lemma shift (hx : JetSpan B S X N g x) (hBS : B.toSubring ≤ S)
    (hX : X ∈ S) (hg : ∀ i, g i ∈ S) (n : ℕ) :
    JetSpan B S X N g (X^n*x) := by
  apply InSpanMod.mul_left hx hBS (S.pow_mem hX _)
  rintro ⟨i,j⟩
  change JetSpan B S X N g (X^n*(X^i.val*g j))
  rw [← mul_assoc, ← pow_add]
  exact Xmul hX (hg j) _

lemma Xpow (h1 : JetSpan B S X N g 1) (hBS : B.toSubring ≤ S)
    (hX : X ∈ S) (hg : ∀ i, g i ∈ S) (n : ℕ) :
    JetSpan B S X N g (X^n) := by simpa only [mul_one] using h1.shift hBS hX hg n

lemma comp (hx : JetSpan B S X N f x) (hBS : B.toSubring ≤ S)
    (hX : X ∈ S) (hg : ∀ i, g i ∈ S) (hf : ∀ i, JetSpan B S X N g (f i)) :
    JetSpan B S X N g x := by
  apply InSpanMod.comp hx hBS
  exact fun i => (hf i.2).shift hBS hX hg i.1.val

/-- Products are reduced on pairs of generators, then shifted and truncated. -/
lemma mul (hx : JetSpan B S X N f x) (hy : JetSpan B S X N g y)
    (hBS : B.toSubring ≤ S) (hX : X ∈ S)
    (hf : ∀ i, f i ∈ S) (hg : ∀ i, g i ∈ S) (hb : ∀ i, b i ∈ S)
    (hfg : ∀ i j, JetSpan B S X N b (f i*g j)) : JetSpan B S X N b (x*y) := by
  apply InSpanMod.mul hx hy hBS hX (fun i => S.mul_mem (S.pow_mem hX _) (hf i.2))
    (fun i => S.mul_mem (S.pow_mem hX _) (hg i.2))
  rintro ⟨a,i⟩ ⟨d,j⟩
  change JetSpan B S X N b (X^a.val*f i*(X^d.val*g j))
  rw [mul_mul_mul_comm, ← pow_add]
  exact (hfg i j).shift hBS hX hb _

lemma pow (hx : JetSpan B S X N g x) (hBS : B.toSubring ≤ S) (hX : X ∈ S)
    (hg : ∀ i, g i ∈ S) (h1 : JetSpan B S X N g 1)
    (hgg : ∀ i j, JetSpan B S X N g (g i*g j)) (n : ℕ) :
    JetSpan B S X N g (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact h1
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hx hBS hX hg hg hg hgg

lemma aux [Fintype ι] [Fintype κ] (hBS : B.toSubring ≤ S)
    (happ : ∀ i, JetSpan B S X N g (f i))
    (hcard : N * Fintype.card κ < Fintype.card ι) :
    ∃ c : ι → B, (∃ i, c i ≠ 0) ∧ Scaled S X N (∑ i, c i • f i) := by
  unfold JetSpan at happ
  exact span_aux hBS happ (by simpa only [Fintype.card_prod, Fintype.card_fin] using hcard)

lemma card [Fintype ι] [Fintype κ] (hBS : B.toSubring ≤ S)
    (happ : ∀ i, JetSpan B S X N g (f i)) (hf : LinearIndependent B f)
    (hbar : ∀ c : ι → B, Scaled S X N (∑ i, c i • f i) → (∑ i, c i • f i) = 0) :
    Fintype.card ι ≤ N * Fintype.card κ := by
  unfold JetSpan at happ
  simpa only [Fintype.card_prod, Fintype.card_fin] using span_card hBS happ hf hbar

end JetSpan
end
end SeamAI
