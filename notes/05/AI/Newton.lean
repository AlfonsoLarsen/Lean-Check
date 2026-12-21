module
public import Star.GridStable

/-! Lifting an omitted atom in the original prefix field.
The relative correction is polynomial in the old approximation,
with a single division by the known exact power. -/
@[expose] public section
open Kepler.Moving Star
namespace SeamAI
noncomputable section
variable {K : Type} [Field K] {U x y : K} {S : Subring K} {F : Subfield K}
  {n m : ℕ}

lemma scAdd (a : Scaled S U n x) (b : Scaled S U n y) : Scaled S U n (x+y) := by
  obtain ⟨v,hv,rfl⟩ := a
  obtain ⟨w,hw,rfl⟩ := b
  exact ⟨v+w, S.add_mem hv hw, mul_add .. |>.symm⟩

lemma scNeg (a : Scaled S U n x) : Scaled S U n (-x) := by
  obtain ⟨v,hv,rfl⟩ := a
  exact ⟨-v, S.neg_mem hv, (mul_neg ..).symm⟩

lemma scMul (a : Scaled S U n x) (b : y ∈ S) : Scaled S U n (x*y) := by
  obtain ⟨v,hv,rfl⟩ := a
  exact ⟨v*y, S.mul_mem hv b, mul_assoc ..⟩

lemma scMem (hu : U ∈ S) (a : Scaled S U n x) : x ∈ S := by
  obtain ⟨v,hv,rfl⟩ := a
  exact S.mul_mem (S.pow_mem hu _) hv

lemma scZero (S : Subring K) (U : K) (n : ℕ) : Scaled S U n 0 :=
  ⟨0, S.zero_mem, (mul_zero _).symm⟩

/-- Elements represented to all finite orders inside the subfield F. -/
def near (F : Subfield K) (S : Subring K) (U : K) : Subring K where
  carrier := {z | z ∈ S ∧ ∀ n, ∃ a ∈ F, a ∈ S ∧ Scaled S U n (a-z)}
  zero_mem' := ⟨S.zero_mem, fun n => ⟨0,F.zero_mem,S.zero_mem,by rw [sub_self]; exact scZero ..⟩⟩
  one_mem' := ⟨S.one_mem, fun n => ⟨1,F.one_mem,S.one_mem,by rw [sub_self]; exact scZero ..⟩⟩
  add_mem' := by
    rintro x y ⟨hx,ax⟩ ⟨hy,ay⟩
    refine ⟨S.add_mem hx hy, fun n => ?_⟩
    obtain ⟨a,hf,ha,ea⟩ := ax n
    obtain ⟨b,hg,hb,eb⟩ := ay n
    exact ⟨a+b,F.add_mem hf hg,S.add_mem ha hb, by rw [add_sub_add_comm]; exact scAdd ea eb⟩
  neg_mem' := by
    rintro x ⟨hx,ax⟩
    refine ⟨S.neg_mem hx, fun n => ?_⟩
    obtain ⟨a,hf,ha,ea⟩ := ax n
    exact ⟨-a,F.neg_mem hf,S.neg_mem ha,by rw [show -a - -x = -(a-x) by ring]; exact scNeg ea⟩
  mul_mem' := by
    rintro x y ⟨hx,ax⟩ ⟨hy,ay⟩
    refine ⟨S.mul_mem hx hy, fun n => ?_⟩
    obtain ⟨a,hf,ha,ea⟩ := ax n
    obtain ⟨b,hg,hb,eb⟩ := ay n
    refine ⟨a*b,F.mul_mem hf hg,S.mul_mem ha hb,?_⟩
    rw [show a*b-x*y = (a-x)*b + (b-y)*x by ring]
    exact scAdd (scMul ea hb) (scMul eb hx)

lemma near_mem (h : x ∈ F) (h' : x ∈ S) : x ∈ near F S U :=
  ⟨h',fun n => ⟨x,h,h',by rw [sub_self]; exact scZero ..⟩⟩

lemma near_inv (hst : Stable S U) (hu : U ∈ S) (hx : x ∈ near F S U)
    (hx0 : x ≠ 0) (hxi : x⁻¹ ∈ S) : x⁻¹ ∈ near F S U := by
  refine ⟨hxi, fun n => ?_⟩
  obtain ⟨a,ha,_,ea⟩ := hx.2 (n+1)
  obtain ⟨ha0,hai⟩ := hst.unit (ea.weaken hu (by omega : 1 ≤ n+1)) hxi hx0
  refine ⟨a⁻¹,F.inv_mem ha,hai,?_⟩
  rw [show a⁻¹-x⁻¹ = (-(a-x))*(a⁻¹*x⁻¹) by field_simp; ring]
  exact scMul (scNeg (ea.weaken hu (by omega))) (S.mul_mem hai hxi)

variable [CharZero K]

/-- With x^d exact, an error U^n in the ratio becomes U^(2n). -/
lemma double_precision (hu : U ∈ S) (_hx : x ≠ 0)
    {d : ℕ} (hd : 0 < d) (hi : (d:K)⁻¹ ∈ S)
    (h : Scaled S U n (y / x - 1)) :
    Scaled S U (n+n) ((y * (1 + (1 - y^d / x^d) * (d:K)⁻¹)) / x - 1) := by
  let z := y / x
  have e : Scaled S U n (z-1) := h
  have hz : z ∈ S := by simpa using S.add_mem (scMem hu e) S.one_mem
  let t := restPow d z 1
  have ht : t ∈ S := restPow_mem hz S.one_mem _
  have hd0 : (d:K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hh := expand_pow d z 1
  simp only [one_pow, mul_one] at hh
  have heq : (y * (1 + (1 - y^d / x^d) * (d:K)⁻¹)) / x - 1 =
      (z-1)^2 * (-(1+z*t*(d:K)⁻¹)) := by
    rw [mul_div_right_comm, ← div_pow]
    change z * (1+(1-z^d)*(d:K)⁻¹)-1 = _
    rw [hh]
    unfold t
    field_simp
    ring
  rw [heq]
  apply scMul _ (S.neg_mem (S.add_mem S.one_mem (S.mul_mem (S.mul_mem hz ht) hi)))
  obtain ⟨c,hc,hc'⟩ := e
  exact ⟨c^2,S.pow_mem hc 2, by rw [hc', mul_pow, pow_add, sq (U^n)]⟩

lemma recover_atom (hu : U ∈ S) {d : ℕ} (hd : 0 < d) (hi : (d:K)⁻¹ ∈ S)
    (hx : x ∈ S) (hx0 : x ≠ 0) (hp : x^d ∈ F)
    (h : ∃ y ∈ F, Scaled S U 1 (y / x - 1)) : x ∈ near F S U := by
  have good (k : ℕ) : ∃ y ∈ F, Scaled S U (k+1) (y / x - 1) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      obtain ⟨a,ha,ea⟩ := ih
      have ha' : a * (1 + (1 - a^d / x^d) * (d:K)⁻¹) ∈ F :=
        F.mul_mem ha (F.add_mem F.one_mem (F.mul_mem (F.sub_mem F.one_mem
          (F.div_mem (F.pow_mem ha d) hp)) (F.inv_mem (nat_mem F.toSubring d))))
      exact ⟨_,ha',(double_precision hu hx0 hd hi ea).weaken hu (by omega)⟩
  refine ⟨hx, fun n => ?_⟩
  obtain ⟨a,ha,ea⟩ := good n
  have hsc := scMul (ea.weaken hu (by omega : n ≤ n+1)) hx
  rw [sub_mul, div_mul_cancel₀ _ hx0, one_mul] at hsc
  exact ⟨a,ha,by simpa using S.add_mem (scMem hu hsc) hx,hsc⟩

end
end SeamAI
