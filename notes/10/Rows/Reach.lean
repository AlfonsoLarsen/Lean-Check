module
public import AI.Newton
public import AI.Obstruction

/-! Approximation to arbitrary order by a linear span. -/
@[expose] public section
open Kepler.Moving Star SeamAI
namespace RowAI

/-- Every required precision may use a different finite linear combination. -/
def Reach {K : Type} [Field K] (F : Subfield K) (S : Subring K) (X : K)
    (s : Set K) (y : K) : Prop :=
  ∀ n : ℕ, ∃ z ∈ Submodule.span F s, Scaled S X n (y-z)

variable {K : Type} [Field K] {F G : Subfield K} {S : Subring K}
    {X a y : K} {s r : Set K}

lemma Reach.of_span (hy : y ∈ Submodule.span F s) : Reach F S X s y :=
  fun n => ⟨y, hy, by rw [sub_self]; exact scZero S X n⟩

private lemma scaled_pole_aux {k n : ℕ} (hc : X^k*a ∈ S)
    (he : Scaled S X (n+k) y) : Scaled S X n (y*a) := by
  obtain ⟨c,hc',rfl⟩ := he
  exact ⟨_, S.mul_mem hc hc', by rw [pow_add]; ring⟩

lemma scaled_pole (_hx0 : X ≠ 0) {k n : ℕ} (hc : X^k*a ∈ S)
    (he : Scaled S X (n+k) y) : Scaled S X n (y*a) :=
  scaled_pole_aux hc he

/-- Approximation is transitive across a change of coefficient field when
a finite loss of precision suffices for each scalar. -/
lemma Reach.lift (h : Reach F S X s y) (hle : F ≤ G)
    (hp : ∀ c ∈ G, ∃ k : ℕ, X^k*c ∈ S)
    (hs : ∀ x ∈ s, Reach G S X r x) : Reach G S X r y := by
  have hspan (x : K) (hx : x ∈ Submodule.span F s) : Reach G S X r x := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact hs x hx
    | zero => exact Reach.of_span (Submodule.zero_mem _)
    | add x z _ _ hx hz =>
      intro n
      obtain ⟨a,ha,ea⟩ := hx n
      obtain ⟨b,hb,eb⟩ := hz n
      exact ⟨a+b, (Submodule.span G r).add_mem ha hb, by
        rw [add_sub_add_comm]; exact scAdd ea eb⟩
    | smul c x _ hx =>
      intro n
      let d : G := ⟨c, hle c.property⟩
      obtain ⟨k,hk⟩ := hp c (hle c.property)
      obtain ⟨a,ha,ea⟩ := hx (n+k)
      refine ⟨d • a, (Submodule.span G r).smul_mem d ha, ?_⟩
      change Scaled S X n ((c:K)*x - (c:K)*a)
      rw [← mul_sub, mul_comm]
      exact scaled_pole_aux hk ea
  intro n
  obtain ⟨x,hx,ex⟩ := h n
  obtain ⟨z,hz,ez⟩ := hspan x hx n
  exact ⟨z,hz, by simpa only [sub_add_sub_cancel] using scAdd ex ez⟩

end RowAI
