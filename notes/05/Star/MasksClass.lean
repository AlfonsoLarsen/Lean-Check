module

public import Star.Masks

/-! A single test independent of the auxiliary degree. -/

@[expose] public section
open Filter Topology Polynomial
namespace SeamStar
noncomputable section
open Seam

/-- The whole class represented by weight v on row zero. A pair (k,i)
satisfies i (a/b)^k = v. The finite bounds are exact by maskClass_iff. -/
def maskClass (a b v : ℕ) : Finset (ℕ × ℕ) :=
  (box v (v+1)).filter fun p => p.2 * a^p.1 = v * b^p.1

theorem maskClass_iff {a b v : ℕ} (hab : b < a) (hb : 2 ≤ b) (hc : a.Coprime b)
    (hv : 0 < v) (k i : ℕ) :
    (k,i) ∈ maskClass a b v ↔ i * a^k = v * b^k := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun he => ?_⟩
  have ha0 : 0 < a := by omega
  have hdiv : a^k ∣ v := (hc.pow k k).dvd_of_dvd_mul_right (by rw [← he]; exact dvd_mul_left _ _)
  have hk : k < v :=
    (Nat.lt_pow_self (n := k) (a := a) (by omega)).trans_le (Nat.le_of_dvd hv hdiv)
  have hi : i ≤ v := Nat.le_of_mul_le_mul_right
    (he.le.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_left hab.le k))) (pow_pos ha0 k)
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hk, Finset.mem_range.mpr (by omega)⟩, he⟩

private theorem maskClass_translate {a b v J j k i : ℕ} (hab : b < a) (hb : 2 ≤ b)
    (hJ : j+k ≤ J) :
    wt a b J (j+k,i) = v*(a^j * b^(J-j)) ↔ i*a^k = v*b^k := by
  have hm : 0 < a^j * b^(J-(j+k)) :=
    Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have h1 : wt a b J (j+k,i) = i*a^k * (a^j * b^(J-(j+k))) := by
    change i * (a^(j+k) * b^(J-(j+k))) = _
    rw [pow_add]
    ring
  have h2 : v*(a^j*b^(J-j)) = v*b^k * (a^j * b^(J-(j+k))) := by
    rw [show J-j = k+(J-(j+k)) by omega, pow_add]
    ring
  rw [h1,h2]
  exact ⟨Nat.mul_right_cancel hm, fun e => by rw [e]⟩

private theorem maskClass_fits {a b v J j k i : ℕ} (hab : b < a) (hb : 2 ≤ b)
    (hj : j < J) (hv : 0 < v)
    (hA : v * (a^j * b^(J-j)) < a^J) (he : i*a^k = v*b^k) :
    j+k < J := by
  have ha : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hi : 0 < i := by
    by_contra! hi
    have hpos : 0 < i*a^k := by rw [he]; exact Nat.mul_pos hv (pow_pos hb0 _)
    rw [show i = 0 by omega, zero_mul] at hpos
    omega
  by_contra! h
  have hg : v*b^(J-j) < a^(J-j) := by
    apply Nat.lt_of_mul_lt_mul_left (a := a^j)
    rw [← pow_add, Nat.add_sub_of_le hj.le]
    exact lt_of_eq_of_lt (by ring) hA
  let l := k-(J-j)
  have hkl : J-j+l=k := by unfold l; omega
  have hh := Nat.mul_lt_mul_of_pos_right hg (pow_pos hb0 l)
  rw [mul_assoc, ← pow_add, hkl, ← he] at hh
  have hle : a^(J-j) * b^l ≤ a^k := by
    exact (Nat.mul_le_mul_left (a^(J-j)) (Nat.pow_le_pow_left hab.le l)).trans
      (by rw [← pow_add,hkl])
  exact hh.not_ge (hle.trans (Nat.le_mul_of_pos_left _ hi))

private theorem maskClass_no_earlier {a b v J j k i : ℕ}
    (hb : 2 ≤ b) (hc : a.Coprime b) (hv' : ¬ b ∣ v) (hj : j < J)
    (he : wt a b J (k,i) = v*(a^j*b^(J-j))) : j ≤ k := by
  by_contra! h
  change i * (a^k * b^(J-k)) = v * (a^j * b^(J-j)) at he
  have hd : b^(J-j+1) ∣ v * (a^j * b^(J-j)) := by
    rw [← he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (Nat.pow_dvd_pow b (show J-j+1 ≤ J-k by omega)) _) _
  rw [pow_succ', ← mul_assoc] at hd
  have ht := Nat.dvd_of_mul_dvd_mul_right (pow_pos (show 0 < b by omega) _) hd
  exact hv' ((hc.symm.pow_right _).dvd_of_dvd_mul_right ht)

theorem maskClass_sum {a b v J j d : ℕ}
    (hab : b < a) (hb : 2 ≤ b) (hc : a.Coprime b) (hv' : ¬ b ∣ v)
    (hj : j < J) (hd : v < d) (hA : v * (a^j * b^(J-j)) < a^J)
    (α : ℂ) (u : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (n : ℕ) :
    (∑ p ∈ maskClass a b v, c (n+j+p.1) p.2 * α^(p.2 * u (n+j+p.1))) =
    ∑ p ∈ (box J d).filter (fun p => wt a b J p = v*(a^j*b^(J-j))),
      c (n+p.1) p.2 * α^(p.2 * u (n+p.1)) := by
  have hv : 0 < v := Nat.pos_of_ne_zero (fun e => hv' (e.symm ▸ dvd_zero _))
  apply Finset.sum_bij (fun p _ => (j+p.1,p.2))
  · rintro ⟨k,i⟩ h
    have he := (maskClass_iff hab hb hc hv k i).mp h
    have hjk := maskClass_fits hab hb hj hv hA he
    have hi : i < v+1 := Finset.mem_range.mp
      (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hjk, Finset.mem_range.mpr (show i < d by omega)⟩,?_⟩
    exact (maskClass_translate hab hb hjk.le).mpr he
  · rintro ⟨k,i⟩ _ ⟨l,t⟩ _ he
    simp only [Prod.mk.injEq, Nat.add_right_inj] at he ⊢
    exact he
  · rintro ⟨k,i⟩ h
    obtain ⟨ht,he⟩ := Finset.mem_filter.mp h
    have hk : k < J := Finset.mem_range.mp (Finset.mem_product.mp ht).1
    have hk' := maskClass_no_earlier hb hc hv' hj he
    refine ⟨(k-j,i), (maskClass_iff hab hb hc hv _ _).mpr ?_, Prod.ext
      (Nat.add_sub_of_le hk') rfl⟩
    apply (maskClass_translate hab hb (show j+(k-j) ≤ J by omega)).mp
    rwa [Nat.add_sub_of_le hk']
  · intro p _
    simp only [Nat.add_assoc]


/-- Any one fixed surviving class supplies witnesses at all auxiliary degrees. -/
theorem maskWitness_of_class {a b v : ℕ} (hab : b < a) (hb : 2 ≤ b)
    (hc : a.Coprime b) (hv' : ¬ b ∣ v)
    (α : ℂ) (u : ℕ → ℕ) (c : ℕ → ℕ → ℂ)
    (hf : ∃ᶠ k in atTop, ∑ p ∈ maskClass a b v,
      c (k+p.1) p.2 * α^(p.2 * u (k+p.1)) ≠ 0) :
    MaskWitness a b α u c := by
  have hv : 0 < v := Nat.pos_of_ne_zero (fun e => hv' (e.symm ▸ dvd_zero _))
  intro D hD
  obtain ⟨L,J,j,d,hL,hj,hd,hg,hnd,hA,hB⟩ := choose_window hab hb hc hD hv
  refine ⟨L,J,d,v*(a^j*b^(J-j)),hL,hg,hnd,hA,hB, Filter.frequently_atTop.mpr fun t => ?_⟩
  obtain ⟨n,hn,hc'⟩ := Filter.frequently_atTop.mp hf (t+j)
  refine ⟨n-j,by omega,?_⟩
  rwa [← maskClass_sum hab hb hc hv' hj hd hA α u c, Nat.sub_add_cancel (show j ≤ n by omega)]

/-- The short-return argument for a single class tolerates a moving
nonzero common multiplier. Coefficients in all other classes are unrestricted. -/
theorem maskClass_projective {a b v : ℕ} (hab : b < a) (hb : 2 ≤ b)
    (hc : a.Coprime b) (hv' : ¬ b ∣ v)
    (α : ℂ) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((a:ℝ) / b)))
    (c : ℕ → ℕ → ℂ) (f : ℕ → ℂ)
    (hnz : ∃ p ∈ maskClass a b v, f p.2 ≠ 0)
    (hprop : ∀ᶠ k in atTop, ∃ z : ℂ, z ≠ 0 ∧
      ∀ p ∈ maskClass a b v, c (k+p.1) p.2 = z * f p.2) :
    ∃ᶠ k in atTop, ∑ p ∈ maskClass a b v,
      c (k+p.1) p.2 * α^(p.2 * u (k+p.1)) ≠ 0 := by
  classical
  have hv : 0 < v := Nat.pos_of_ne_zero (fun e => hv' (e.symm ▸ dvd_zero _))
  let E : Subfield ℂ := ⊤
  let x : E := ⟨α, Subfield.mem_top _⟩
  let F (i : ℕ) : E := ⟨f i, Subfield.mem_top _⟩
  let I := (maskClass a b v).filter (fun p => f p.2 ≠ 0)
  have hi : I.Nonempty := by
    obtain ⟨p,hp',hn⟩ := hnz
    exact ⟨p,Finset.mem_filter.mpr ⟨hp',hn⟩⟩
  have hI (p) (h : p ∈ I) :
      p.1 ≤ v ∧ p.2 * (a^p.1 * b^(v-p.1)) = v*b^v ∧ F p.2 ≠ 0 := by
    obtain ⟨hT,hne⟩ := Finset.mem_filter.mp h
    obtain ⟨hp',he⟩ := Finset.mem_filter.mp hT
    have hk : p.1 ≤ v := (Finset.mem_range.mp (Finset.mem_product.mp hp').1).le
    refine ⟨hk,?_,fun e => hne (congrArg E.subtype e)⟩
    rw [← mul_assoc, he, mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
  have hx : x ≠ 0 := fun e => ha0 (congrArg E.subtype e)
  have hf := frequent_class hab hb hc hu hp hlim hx ha1 F I hi v _
    (Nat.mul_pos hv (pow_pos (show 0 < b by omega) v)) hI
  refine (hf.and_eventually hprop).mono fun k h => ?_
  obtain ⟨hk,z,hz,hcoeff⟩ := h
  have hh : (∑ p ∈ I, f p.2 * α^(p.2 * u (k+p.1))) ≠ 0 := by
    intro hzero
    apply hk
    apply E.subtype.injective
    simp only [map_sum, map_mul, map_pow, map_zero]
    exact hzero
  have hs : (∑ p ∈ I, f p.2 * α^(p.2 * u (k+p.1))) =
      ∑ p ∈ maskClass a b v, f p.2 * α^(p.2 * u (k+p.1)) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hT hN
    have h0 : f p.2 = 0 :=
      by_contra fun h' => hN (Finset.mem_filter.mpr ⟨hT,h'⟩)
    rw [h0,zero_mul]
  refine ne_of_eq_of_ne ?_ (mul_ne_zero hz hh)
  rw [hs,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p hp' => by rw [hcoeff p hp', mul_assoc]

variable {ι : Type*} [Finite ι]
variable (P Q : ι → Polynomial ℂ)
    (hP : ∀ i n, IsAlgebraic ℚ ((P i).coeff n))
    (hQ : ∀ i n, IsAlgebraic ℚ ((Q i).coeff n))
    (hP0 : ∀ i, (P i).eval 0 = 0) (hQ0 : ∀ i, (Q i).eval 0 = 1)
    (α : ℂ) (ha : IsAlgebraic ℚ α) (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    (σ : ℕ → ι)

include hP hQ hP0 hQ0 ha ha0 ha1 hu hp in
/-- One complete surviving class is sufficient. -/
theorem masks_of_class {a b v : ℕ} (hab : b < a) (hb : 2 ≤ b)
    (hc : a.Coprime b)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((a:ℝ) / b)))
    (hv' : ¬ b ∣ v)
    (hf : ∃ᶠ k in atTop, ∑ p ∈ maskClass a b v,
      maskCoeff (P (σ (k+p.1))) (Q (σ (k+p.1))) p.2 * α^(p.2 * u (k+p.1)) ≠ 0) :
    Transcendental ℚ (∑' k, (P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k)) :=
  masks_of_witness P Q hP hQ hP0 hQ0 α ha ha0 ha1 u hu hp σ hab hb hc hlim
    (maskWitness_of_class hab hb hc hv' α u (fun k => maskCoeff (P (σ k)) (Q (σ k))) hf)

include hP hQ hP0 hQ0 ha ha0 ha1 hu hp in
/-- It is enough for the vector of row coefficients along one class to
be eventually projectively constant and nonzero. -/
theorem masks_of_projective_class {a b v : ℕ} (hab : b < a) (hb : 2 ≤ b)
    (hc : a.Coprime b)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((a:ℝ) / b)))
    (hv' : ¬ b ∣ v)
    (f : ℕ → ℂ) (hnz : ∃ p ∈ maskClass a b v, f p.2 ≠ 0)
    (hprop : ∀ᶠ k in atTop, ∃ z : ℂ, z ≠ 0 ∧
      ∀ p ∈ maskClass a b v,
        maskCoeff (P (σ (k+p.1))) (Q (σ (k+p.1))) p.2 = z * f p.2) :
    Transcendental ℚ (∑' k, (P (σ k)).eval (α ^ u k) / (Q (σ k)).eval (α ^ u k)) :=
  masks_of_class P Q hP hQ hP0 hQ0 α ha ha0 ha1 u hu hp σ hab hb hc hlim hv'
    (maskClass_projective hab hb hc hv' α ha0 ha1 u hu hp hlim
      (fun k => maskCoeff (P (σ k)) (Q (σ k))) f hnz hprop)

end
end SeamStar
