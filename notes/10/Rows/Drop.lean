module
public import Rows.Reach
public import Rows.GridScale
public import Rows.GridGap

/-! A power approximated at every precision eliminates one generator.
The uniform bound on the inverse of the separating coefficient is the key
point when that coefficient varies with the requested precision. -/
@[expose] public section
open Kepler.Moving Star SeamAI
namespace RowAI
noncomputable section
variable {K : Type} [Field K] {S : Subring K} {X t b : K}

private lemma inverse_bound (hval : ∀ v : K, v ∉ S → v⁻¹ ∈ S)
    (ht0 : t ≠ 0) (ht : t ∈ S) {d : ℕ} (hd : 0 < d) (hb : b ∈ S)
    (he : X = t^d*b) {n : ℕ} {y : K} (hy : ¬ Scaled S t n y) :
    y ≠ 0 ∧ X^n * y⁻¹ ∈ S := by
  have hs : y / t^n ∉ S := fun h => hy ⟨_,h,(mul_div_cancel₀ y (pow_ne_zero n ht0)).symm⟩
  have hi := hval _ hs
  rw [inv_div, div_eq_mul_inv] at hi
  refine ⟨fun h => hy (h.symm ▸ scZero S t n), ?_⟩
  have hle : n ≤ d*n := Nat.le_mul_of_pos_left _ hd
  rw [he, mul_pow, ← pow_mul, ← Nat.sub_add_cancel hle, pow_add]
  convert S.mul_mem (S.mul_mem (S.pow_mem ht (d*n-n)) (S.pow_mem hb n)) hi using 1
  ring

/-- The element t^w a belongs to the closure of the old span. Its coefficient
at a differs from t^w by an amount whose inverse has a fixed pole bound. -/
theorem drop_one {F G : Subfield K}
    (hval : ∀ v : K, v ∉ S → v⁻¹ ∈ S)
    (hx0 : X ≠ 0) (ht0 : t ≠ 0) (ht : t ∈ S) {d : ℕ} (hd : 0 < d)
    (hb : b ∈ S) (he : X = t^d*b)
    (hle : F ≤ G) (htg : t ∈ G) {w : ℕ}
    (hgap : ∀ c ∈ F, ¬ Scaled S t (w+1) (t^w-c))
    {a : K} {s : Set K} (h : Reach F S X (insert a s) (t^w*a)) :
    Reach G S X s a := by
  intro n
  obtain ⟨y,hy,ey⟩ := h (n+(w+1))
  obtain ⟨c,z,hz,rfl⟩ := Submodule.mem_span_insert.mp hy
  have hz' : z ∈ Submodule.span G s := by
    clear hy ey
    induction hz using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
    | smul k x _ hx => exact Submodule.smul_mem _ (⟨k.val,hle k.property⟩ : G) hx
  obtain ⟨hne,hbound⟩ := inverse_bound hval ht0 ht hd hb he (hgap c c.property)
  let v : G := ⟨(t^w-(c:K))⁻¹, G.inv_mem (G.sub_mem (G.pow_mem htg _) (hle c.property))⟩
  refine ⟨v • z, Submodule.smul_mem _ v hz', ?_⟩
  have ep := scaled_pole hx0 hbound ey
  rw [Subfield.smul_def, smul_eq_mul] at ep ⊢
  change Scaled S X n (a - (t^w-(c:K))⁻¹ * z)
  rw [show a - (t^w-(c:K))⁻¹ * z =
    (t^w*a - ((c:K)*a + z)) * (t^w-(c:K))⁻¹ by field_simp; ring]
  exact ep

theorem reach_product {F D : Subfield K} (hx0 : X ≠ 0)
    {a y : K} {s : Set K} (ha : a ∈ D) (hp : ∃ k : ℕ, X^k*a ∈ S)
    (hD : ∀ z ∈ D, Reach F S X s z)
    (hy : ∀ n : ℕ, ∃ z ∈ D, Scaled S X n (z-y)) :
    Reach F S X s (y*a) := by
  intro n
  obtain ⟨k,hk⟩ := hp
  obtain ⟨z,hz,he⟩ := hy (n+k)
  obtain ⟨v,hv,ev⟩ := hD _ (D.mul_mem hz ha) n
  have h := scAdd ev (scNeg (scaled_pole hx0 hk he))
  rw [sub_mul, neg_sub, sub_add_sub_cancel'] at h
  exact ⟨v,hv,h⟩

end
end RowAI
