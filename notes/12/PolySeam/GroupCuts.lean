module
public import PolySeam.BoundedCuts
public import PolySeam.Rigidity

@[expose] public section
/-! # Combine repeated words before applying the determinant -/
noncomputable section
namespace PolySeam
open Filter Topology Finset
variable {ι : Type} [Fintype ι] {b : ℕ} (S : ι → Stream b)

theorem group_cuts (hb : 1 < b) (s : Finset (List ι))
    (hperm : ∀ t ∈ s, ∀ u ∈ s, t.Perm u → t = u)
    (F : Finset (List (ι × ℤ))) (q : ℕ) (hF : F.Nonempty)
    (hmem : ∀ u ∈ F, u.map Prod.fst ∈ s ∧ u.length = q ∧ Rigid (weight S) (correction S) u)
    (hw : ∀ u ∈ F, ∀ v ∈ F, (u.map (weight S)).sum = (v.map (weight S)).sum) :
    ∃ J : ℕ, ∀ᶠ n in atTop, ∀ p : List ι → ℤ, (∀ t ∈ s, p t ≠ 0) →
      ∃ i : Fin J, ∑ v ∈ F, coeff S p (realize S (n+i.val) v) /
        (b:ℝ)^target S v (n+i.val) ≠ 0 := by
  classical
  obtain ⟨l,hl⟩ := hF
  let f (v : List (ι × ℤ)) := -(v.map (correction S)).sum
  let V := F.image f
  let J := V.card
  let e : Fin J ↪o ℝ := V.orderEmbOfFin rfl
  have hr : Set.range e = (V : Set ℝ) := V.range_orderEmbOfFin rfl
  have hex (j : Fin J) : ∃ u ∈ F, f u = e j := mem_image.mp (V.orderEmbOfFin_mem rfl j)
  choose u hu he using hex
  let G (j : Fin J) := F.filter (fun v => f v = e j)
  have hG (j : Fin J) : (G j).Nonempty := ⟨u j, mem_filter.mpr ⟨hu j,he j⟩⟩
  have hsame (j : Fin J) (v : List (ι × ℤ)) (hv : v ∈ G j) :
      v.Perm (u j) ∧ v.map Prod.fst = (u j).map Prod.fst := by
    obtain ⟨hv',heq⟩ := mem_filter.mp hv
    have hp := (hmem _ (hu j)).2.2.unique v
      (by rw [(hmem v hv').2.1,(hmem _ (hu j)).2.1]) (hw _ hv' _ (hu j))
      (neg_injective (heq.trans (he j).symm))
    exact ⟨hp,hperm _ (hmem _ hv').1 _ (hmem _ (hu j)).1 (hp.map Prod.fst)⟩
  let E (n : ℕ) (j : Fin J) := target S (u j) n
  let A (n : ℕ) (j : Fin J) := signedAmplitude S n (u j)
  let L (n : ℕ) := (l.map (weight S)).sum * radixScale b n
  let m (j : Fin J) := ((u j).map (correction S)).sum
  have hm : StrictAnti m := by
    intro i j hij
    have h := e.strictMono hij
    rw [← he i, ← he j] at h
    exact neg_lt_neg_iff.mp h
  have hE (j : Fin J) : Tendsto (fun n => ((E n j : ℝ) - L n) / (b:ℝ)^n) atTop (𝓝 (m j)) := by
    unfold E L m
    rw [hw l hl _ (hu j)]
    exact target_second S (u j)
  have hcuts := bounded_cuts (show (1:ℝ) < b by exact_mod_cast hb) E A L hm hE
    (fun j => signed_bounds S hb (u j))
  refine ⟨J,?_⟩
  filter_upwards [hcuts] with n hn
  intro p hp
  let z (j : Fin J) := ((G j).card:ℝ) * (p ((u j).map Prod.fst) : ℝ) * (-1:ℝ)^(u j).length
  have hne : z ≠ 0 := by
    obtain ⟨j,_⟩ : f l ∈ Set.range e := by rw [hr]; exact mem_image_of_mem _ hl
    have hc : 0 < (G j).card := card_pos.mpr (hG j)
    have hp' : (p ((u j).map Prod.fst) : ℝ) ≠ 0 := by exact_mod_cast hp _ (hmem _ (hu j)).1
    intro h
    have : z j ≠ 0 := mul_ne_zero (mul_ne_zero (by positivity) hp') (pow_ne_zero _ (by norm_num))
    exact this (congrFun h j)
  obtain ⟨i,hi⟩ := hn z hne
  refine ⟨i,?_⟩
  let N := n+i.val
  let term (v : List (ι × ℤ)) := coeff S p (realize S N v) / (b:ℝ)^target S v N
  change (∑ v ∈ F, term v) ≠ 0
  have hf (v) (hv : v ∈ F) : f v ∈ V := mem_image_of_mem f hv
  rw [← sum_fiberwise_of_maps_to hf term]
  refine Ne.symm (Ne.trans_eq (Ne.symm hi) ?_)
  refine sum_bij (fun j _ => e j) (fun j _ => V.orderEmbOfFin_mem rfl j)
    (fun _ _ _ _ h => e.injective h) ?_ ?_
  · intro y hy
    obtain ⟨j,hj⟩ : y ∈ Set.range e := by rw [hr]; exact hy
    exact ⟨j, mem_univ _, hj⟩
  · intro j _
    have hterm (v) (hv : v ∈ G j) : term v = term (u j) := by
      obtain ⟨hvp,hfst⟩ := hsame j v hv
      have hp' : (realize S N v).Perm (realize S N (u j)) := hvp.map _
      have hcost : target S v N = target S (u j) N :=
        (hp'.map (fun x : ι × ℕ => (S x.1).len x.2)).sum_eq
      have hamp : amplitude S (realize S N v) = amplitude S (realize S N (u j)) :=
        (hp'.map (fun x : ι × ℕ => (S x.1).u x.2)).prod_eq
      unfold term
      rw [hcost, coeff, coeff, realize_fst, realize_fst, hamp, hfst]
    change z j * (A N j / (b:ℝ)^E N j) = ∑ v ∈ G j, term v
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    unfold z A E term signedAmplitude coeff
    rw [realize_fst]
    have hone : (-1:ℝ)^(u j).length * (-1:ℝ)^(u j).length = 1 := by
      rw [← mul_pow]; simp
    linear_combination (((G j).card:ℝ) * (p ((u j).map Prod.fst) : ℝ) *
      amplitude S (realize S N (u j)) / (b:ℝ)^target S (u j) N) * hone

end PolySeam
end
