module

public import AI.FreeSet

/-! Selecting a maximal family whose polynomial values are units.
A coordinate already selected has the repeated-coordinate linear equation. -/

@[expose] public section
open MvPolynomial
namespace SeamAI

variable {ι : Type} {K : Type} [Field K]

private theorem empty_free (B : Subfield K) (S : Subring K) (hbs : B.toSubring ≤ S)
    (Z : ι → K) : FreeSet B S (fun i : (∅ : Finset ι) => Z i.val) := by
  intro p hp
  have h : ∃ c : B, p = C c := by
    clear hp
    induction p using MvPolynomial.induction_on with
    | C c => exact ⟨c,rfl⟩
    | add p q h₁ h₂ =>
      obtain ⟨a,rfl⟩ := h₁
      obtain ⟨b,rfl⟩ := h₂
      exact ⟨a+b,(map_add C a b).symm⟩
    | mul_X p i _ => exact (Finset.notMem_empty _ i.property).elim
  obtain ⟨c,rfl⟩ := h
  rw [aeval_C]
  have hc : c ≠ 0 := fun he => hp (by rw [he,map_zero])
  exact ⟨fun he => hc (Subtype.ext he), hbs (B.inv_mem c.property)⟩

theorem many_basis [Fintype ι] (B : Subfield K) (S : Subring K) (hbs : B.toSubring ≤ S)
    (Z : ι → K) :
    ∃ I : Finset ι, FreeSet B S (fun i : I => Z i.val) ∧
      ∀ j : ι, ∃ p : MvPolynomial (Option I) B, p ≠ 0 ∧
        ¬ (aeval (fun o : Option I => o.elim (Z j) (fun i => Z i.val)) p ≠ 0 ∧
          (aeval (fun o : Option I => o.elim (Z j) (fun i => Z i.val)) p)⁻¹ ∈ S) := by
  classical
  let T := Finset.univ.filter fun I : Finset ι => FreeSet B S (fun i : I => Z i.val)
  have hT : T.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,empty_free B S hbs Z⟩⟩
  obtain ⟨I,hI,hmax⟩ := T.exists_max_image Finset.card hT
  refine ⟨I,(Finset.mem_filter.mp hI).2,fun j => ?_⟩
  by_cases hj : j ∈ I
  · refine ⟨X none - X (some ⟨j,hj⟩),fun hz => ?_,fun h => h.1 ?_⟩
    · have e := MvPolynomial.X_injective (sub_eq_zero.mp hz)
      contradiction
    · rw [map_sub,aeval_X,aeval_X]
      exact sub_self _
  let J := insert j I
  have hn : ¬ FreeSet B S (fun i : J => Z i.val) := by
    intro h
    have hc := hmax J (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    rw [show J = insert j I from rfl,Finset.card_insert_of_notMem hj] at hc
    exact Nat.not_succ_le_self _ hc
  obtain ⟨p,hp⟩ := not_forall.mp hn
  obtain ⟨hp,hp'⟩ := not_imp.mp hp
  let f : J → Option I := fun i => if h : i.val ∈ I then some ⟨i.val,h⟩ else none
  let g : Option I → ι := fun o => o.elim j (fun i => i.val)
  have hf (i : J) : g (f i) = i.val := by
    by_cases hi : i.val ∈ I
    · rw [show f i = _ from dite_eq_left hi]; rfl
    · have he := (Finset.mem_insert.mp i.property).resolve_right hi
      rw [show f i = _ from dite_eq_right hi]
      exact he.symm
  have hfi : Function.Injective f := by
    intro i i' he
    exact Subtype.ext ((hf i).symm.trans ((congrArg g he).trans (hf i')))
  refine ⟨rename f p, fun hz => hp (MvPolynomial.rename_injective f hfi
    (hz.trans (map_zero (rename f)).symm)), ?_⟩
  let v := fun o : Option I => o.elim (Z j) (fun i => Z i.val)
  have hcomp : v ∘ f = (fun i : J => Z i.val) := by
    have hv (o : Option I) : v o = Z (g o) := by cases o <;> rfl
    exact funext fun i => (hv (f i)).trans (congrArg Z (hf i))
  rw [aeval_rename,hcomp]
  exact hp'

end SeamAI
