module
public import PolySeam.EffectiveSearch
public import PolySeam.GeometryData

@[expose] public section
namespace PolySeam.Effective
open Finset

variable {ι : Type} {b : ℕ} (S : ι → Stream b)

private theorem decode_realize (n : ℕ) (u : List (ι × ℤ))
    (hu : ∀ x ∈ realize S n u, 0 < x.2) :
    (realize S n u).map (fun x => (x.1, (x.2 : ℤ) - (S x.1).d * (n : ℤ))) = u := by
  unfold realize at *
  rw [List.map_map]
  refine (List.map_congr_left ?_).trans (List.map_id u)
  rintro ⟨i,k⟩ hk
  have h := hu _ (List.mem_map_of_mem hk)
  change 0 < widthAt (S i).d k n at h
  change (i, (widthAt (S i).d k n : ℤ) - (S i).d * (n : ℤ)) = (i,k)
  unfold widthAt at *
  exact Prod.ext rfl (by dsimp; omega)

private theorem far_target {a d g : ℕ}
    (h : 10 * (g : ℝ) ≤ |(a : ℝ) - (d : ℝ)|) :
    a + 8 * g ≤ d - g ∨ d - g + 10 * g ≤ a := by
  rcases le_abs.mp h with hpos | hneg
  · have : d + 10 * g ≤ a := by
      exact_mod_cast (show (d : ℝ) + 10 * g ≤ a by linarith)
    omega
  · have : a + 10 * g ≤ d := by
      exact_mod_cast (show (a : ℝ) + 10 * g ≤ d by linarith)
    omega


variable {S} {D L R A C n : ℕ}
variable {t : List ι} {l : List (ι × ℤ)} {G : Finset (List (ι × ℤ))}

private theorem div_le_scale (b n : ℕ) (hL : 1 ≤ L) :
    (((n*b^n)/L : ℕ) : ℝ) ≤ radixScale b n / L := by
  apply (le_div_iff₀ (by exact_mod_cast (show 0 < L by omega) : (0:ℝ) < L)).mpr
  unfold radixScale
  exact_mod_cast Nat.div_mul_le_self (n*b^n) L

private theorem close_nat {i j a : ℕ} (hL : 1 ≤ L)
    (h : |(i:ℝ) - j| ≤ (a:ℝ) / L) :
    j - a/L ≤ i ∧ i ≤ j - a/L + 2*(a/L) := by
  have h' : (a:ℝ)/L < ((a/L:ℕ):ℝ) + 1 := by
    rw [div_lt_iff₀ (by exact_mod_cast (show 0 < L by omega) : (0:ℝ) < L)]
    exact_mod_cast Nat.lt_mul_div_succ a hL |>.trans_eq (Nat.mul_comm _ _)
  obtain ⟨h₁,h₂⟩ := abs_sub_lt_iff.mp (h.trans_lt h')
  have ha : j < i + a/L + 1 := by
    exact_mod_cast (show (j:ℝ) < i + ((a/L:ℕ):ℝ) + 1 by linarith)
  have hb : i < j + a/L + 1 := by
    exact_mod_cast (show (i:ℝ) < j + ((a/L:ℕ):ℝ) + 1 by linarith)
  omega

private theorem far_real {w w' r i j : ℝ} (hr : 0 ≤ r)
    (hw : 30 / (L:ℝ) ≤ |w - w'|) (hi : |i - w*r| ≤ 2*r/L)
    (hj : |j - w'*r| ≤ r/(2*(L:ℝ))) : 10*(r/(L:ℝ)) ≤ |i-j| := by
  have h := mul_le_mul_of_nonneg_right hw hr
  rw [← abs_of_nonneg hr, ← abs_mul, sub_mul, abs_of_nonneg hr] at h
  have h₁ := abs_sub_le (w*r) i (w'*r)
  have h₂ := abs_sub_le i j (w'*r)
  rw [abs_sub_comm (w*r) i] at h₁
  rw [div_mul_eq_mul_div, mul_div_assoc] at h
  rw [mul_div_assoc] at hi
  rw [show r/(2*(L:ℝ)) = r / L / 2 by ring] at hj
  linarith [show 0 ≤ r/(L:ℝ) by positivity]

variable [Fintype ι] [DecidableEq ι]

def present (G : Finset (List (ι × ℤ))) (s : Finset (List ι)) :=
  G.filter (fun u => u.map Prod.fst ∈ s)

/-- The rational certificate and one calendar estimate give the two
integer gaps required in the arithmetic argument. -/
theorem effective_relative (hL : 1 ≤ L) (h : Geometry S D L R A C n)
    (s : Finset (List ι)) (ht : t.length ≤ D)
    (hq : ∀ u ∈ s, u.length ≤ t.length) (hg : Group S D L R t l G) :
    let T := target S l n - (n*b^n)/L
    let g := (n*b^n)/L
    let m := (present G s).image (realize S n)
    T + 10*g ≤ L*(n*b^n) ∧ Set.InjOn (realize S n) ↑(present G s) ∧ m ⊆ terms (n^2) s ∧
    (∀ i ∈ m, T ≤ cost S i ∧ cost S i ≤ T + 2*g) ∧
    (∀ i ∈ terms (n^2) s, i ∉ m → cost S i + 8*g ≤ T ∨ T + 10*g ≤ cost S i) := by
  let g := (n*b^n)/L
  let T := target S l n - g
  have hr : 0 ≤ radixScale b n := by unfold radixScale; positivity
  have hl := hg.full l hg.member
  have he := h.approx l (hl.1.le.trans ht) hl.2.1
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have htop : T + 10*g ≤ L*(n*b^n) := by
    have hdiv := div_le_self hr (show (1:ℝ) ≤ 2*L by linarith)
    have hg' := (div_le_scale b n hL).trans (div_le_self hr hL')
    have ht' := mul_le_mul_of_nonneg_right hg.top hr
    have hreal : (target S l n:ℝ) + 10*(g:ℝ) ≤ L*radixScale b n := by
      unfold g
      linarith only [ht',hg',(abs_le.mp he).2,hdiv,hr]
    unfold radixScale at hreal
    exact (Nat.add_le_add_right (Nat.sub_le _ _) _).trans
      (show target S l n + 10*g ≤ L*(n*b^n) by exact_mod_cast hreal)
  have hf (u) (hu : u ∈ present G s) := (mem_filter.mp hu)
  have hrange (u) (hu : u ∈ present G s) :=
    h.range u ((hg.full _ (hf _ hu).1).1.le.trans ht) (hg.full _ (hf _ hu).1).2.1
  refine ⟨htop,?_,?_,?_,?_⟩
  · intro u hu v hv huv
    have h₁ := decode_realize S n u (fun x hx => (hrange u hu x hx).1)
    have h₂ := decode_realize S n v (fun x hx => (hrange v hv x hx).1)
    rw [huv] at h₁
    exact h₁.symm.trans h₂
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact mem_terms.mpr ⟨by rw [realize_fst]; exact (hf _ hu).2,
      fun x hx => (hrange u hu x hx).2⟩
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨hu',hb',hw⟩ := hg.full _ (hf _ hu).1
    have he' := h.approx u (hu'.le.trans ht) hb'
    rw [hw] at he'
    have hd := abs_sub_le (target S u n:ℝ) ((l.map (weight S)).sum * radixScale b n)
      (target S l n:ℝ)
    rw [abs_sub_comm ((l.map (weight S)).sum * radixScale b n) (target S l n:ℝ)] at hd
    apply close_nat hL (i := target S u n)
    rw [Nat.cast_mul,Nat.cast_pow]
    exact hd.trans ((add_le_add he' he).trans_eq (by unfold radixScale; ring))
  · intro i hi hn
    have hmem := (mem_terms.mp hi).1
    have hlen : i.length ≤ t.length := by simpa using hq _ hmem
    rcases h.rival i (hlen.trans ht) with hbig | ⟨u,hu,hb',heq,herr⟩
    · exact Or.inr (htop.trans ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hbig))
    have hnot : u ∉ G := by
      intro hgu
      have hiu := heq (hlen.trans_eq (hg.full u hgu).1.symm)
      rw [hiu,realize_fst] at hmem
      exact hn (mem_image.mpr ⟨u,mem_filter.mpr ⟨hgu,hmem⟩,hiu.symm⟩)
    have hfar := far_real hr (hg.primary u (mem_box.mpr ⟨hu.trans hlen,hb'⟩) hnot) herr he
    exact far_target ((mul_le_mul_of_nonneg_left (div_le_scale b n hL) (by norm_num : (0:ℝ) ≤ 10)).trans hfar)

end PolySeam.Effective

#print axioms PolySeam.Effective.effective_relative

