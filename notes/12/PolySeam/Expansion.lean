module
public import PolySeam.Words

@[expose] public section

/-! # Exact product expansions with ordered lists of variables -/
noncomputable section
namespace PolySeam
open Finset
variable {ι : Type} [DecidableEq ι] {b : ℕ}

def addLetter (i : ι) (p : ℕ × List (ι × ℕ)) := (i,p.1) :: p.2

omit [DecidableEq ι] in
private theorem addLetter_injective (i : ι) : Function.Injective (addLetter i) := by
  rintro ⟨a,t⟩ ⟨b,u⟩
  simp [addLetter]

def words (H : ℕ) : List ι → Finset (List (ι × ℕ))
  | [] => {[]}
  | i :: t => (range (H+1) ×ˢ words H t).image (addLetter i)

theorem mem_words {H : ℕ} {t : List ι} {v : List (ι × ℕ)} :
    v ∈ words H t ↔ v.map Prod.fst = t ∧ ∀ x ∈ v, x.2 ≤ H := by
  induction t generalizing v with
  | nil =>
    cases v <;> simp [words]
  | cons i t ih =>
    constructor
    · intro h
      rw [words] at h
      obtain ⟨⟨j,r⟩,hjr,rfl⟩ := mem_image.mp h
      obtain ⟨hj,hr⟩ := mem_product.mp hjr
      have ⟨hf,hm⟩ := ih.mp hr
      simp only [addLetter, List.map_cons, hf, List.forall_mem_cons, true_and]
      exact ⟨Nat.le_of_lt_succ (mem_range.mp hj), hm⟩
    · rintro ⟨hf,hm⟩
      cases v with
      | nil => simp at hf
      | cons x r =>
        rcases x with ⟨j,k⟩
        simp only [List.map_cons, List.cons.injEq] at hf
        obtain ⟨rfl,rfl⟩ := hf
        rw [words]
        refine mem_image.mpr ⟨(k,r),mem_product.mpr ⟨?_,ih.mpr ⟨rfl,?_⟩⟩,rfl⟩
        · exact mem_range.mpr (Nat.lt_succ_of_le (hm _ List.mem_cons_self))
        · exact fun y hy => hm _ (List.mem_cons_of_mem _ hy)

theorem words_card (H : ℕ) (t : List ι) : (words H t).card = (H+1)^t.length := by
  induction t with
  | nil => simp [words]
  | cons i t ih =>
    rw [words, card_image_of_injective _ (addLetter_injective _), card_product,
      card_range, ih, List.length_cons, pow_succ']

def terms (H : ℕ) (s : Finset (List ι)) := s.biUnion (words H)

theorem mem_terms {H : ℕ} {s : Finset (List ι)} {v : List (ι × ℕ)} :
    v ∈ terms H s ↔ v.map Prod.fst ∈ s ∧ ∀ x ∈ v, x.2 ≤ H := by
  simp [terms, mem_words]

theorem terms_card (H : ℕ) (s : Finset (List ι)) (q : ℕ)
    (h : ∀ t ∈ s, List.length t ≤ q) :
    (terms H s).card ≤ s.card * (H+1)^q := by
  refine card_biUnion_le.trans ?_
  simpa only [smul_eq_mul] using sum_le_card_nsmul s (fun t => (words H t).card)
    ((H+1)^q) (fun t ht => by
      rw [words_card]
      exact Nat.pow_le_pow_right (by omega) (h t ht))

variable (S : ι → Stream b)
theorem product_expand (H : ℕ) (t : List ι) :
    (t.map (cut S H)).prod =
      ∑ v ∈ words H t, amplitude S v / (b:ℝ)^cost S v := by
  induction t with
  | nil => simp [words, cost, amplitude]
  | cons i t ih =>
    rw [List.map_cons, List.prod_cons, ih, words, sum_image (addLetter_injective i).injOn,
      sum_product]
    unfold cut
    rw [sum_mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun v _ => ?_
    simp only [addLetter, amp_cons, cost_cons, pow_add, div_mul_div_comm]

def coeff (p : List ι → ℤ) (v : List (ι × ℕ)) : ℝ :=
  (p (v.map Prod.fst) : ℝ) * amplitude S v

theorem expansion (H : ℕ) (s : Finset (List ι)) (p : List ι → ℤ) :
    (∑ t ∈ s, (p t : ℝ) * (t.map (cut S H)).prod) =
      ∑ v ∈ terms H s, coeff S p v / (b:ℝ)^cost S v := by
  have hdis : (↑s : Set (List ι)).PairwiseDisjoint (words H) := by
    intro t _ u _ h
    apply disjoint_left.mpr
    intro v hv hu
    exact h ((mem_words.mp hv).1.symm.trans (mem_words.mp hu).1)
  rw [terms, sum_biUnion hdis]
  refine sum_congr rfl fun t _ => ?_
  rw [product_expand, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [coeff, (mem_words.mp hv).1, mul_div_assoc]

end PolySeam
end
