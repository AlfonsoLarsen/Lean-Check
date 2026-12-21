module
public import Jose.Basic
public import Jose.Collision

@[expose] public section

open Filter Topology

namespace Jose
namespace Ratios

/-- Choose a window whose start is just above a large prescribed multiple of N.
Every fixed forward shift is eventually bounded by the square of that multiple. -/
private lemma window {a : ℕ → ℕ} {r : ℝ} (hm : StrictMono a)
    (ht : Tendsto (fun k => (a (k+1):ℝ) / a k) atTop (𝓝 r))
    (N : ℕ → ℕ) (hN : ∀ z, 0 < N z) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ (∀ z, (z+1)*N z ≤ a (k z)) ∧
      ∀ t : ℕ, ∀ᶠ z in atTop, a (k z+t) ≤ (z+1)*(z+1)*N z := by
  have ex (z : ℕ) : ∃ m, (z+1)*N z ≤ a m :=
    ⟨(z+1)*N z, hm.id_le _⟩
  let k := fun z => Nat.find (ex z)
  have hx (z : ℕ) : (z+1)*N z ≤ a (k z) := Nat.find_spec (ex z)
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (a b)] with z hz
    exact hm.le_iff_le.mp (hz.trans ((Nat.le_succ _).trans
      ((Nat.le_mul_of_pos_right _ (hN z)).trans (hx z))))
  refine ⟨k,hk,hx,fun t => ?_⟩
  have hpred := (tendsto_sub_atTop_nat 1).comp hk
  have hs := (shiftRatio hm ht (t+1)).comp hpred
  filter_upwards [hs.eventually (gt_mem_nhds (lt_add_one (r^(t+1)))),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (r^(t+1)+1)), hk.eventually (eventually_gt_atTop 0),
    (hm.tendsto_atTop.comp hpred).eventually (eventually_gt_atTop 0)] with z hlt hz hpos hp
  change (a (k z - 1 + (t+1)):ℝ) / (a (k z - 1):ℝ) < _ at hlt
  rw [show k z - 1 + (t + 1) = k z + t by omega] at hlt
  have hlt' := (div_lt_iff₀ (Nat.cast_pos.mpr hp : 0 < (a (k z - 1):ℝ))).mp
      (hlt.trans_le hz)
  have hat : a (k z + t) < z * a (k z - 1) := by exact_mod_cast hlt'
  have hmin : a (k z - 1) < (z+1)*N z :=
    Nat.lt_of_not_ge (Nat.find_min (ex z) (show k z - 1 < k z by omega))
  rw [mul_assoc]
  exact hat.le.trans (Nat.mul_le_mul (Nat.le_succ _) hmin.le)

private lemma enough {ι : Type} [Fintype ι] (M : ℕ) (b : ℕ → ι → Prop)
    (h : ∀ {j : ι} {s t : ℕ}, b s j → b t j → s = t) :
    ∃ S : Finset ℕ, M ≤ S.card ∧ ∀ t ∈ S, ¬ ∃ j, b t j := by
  classical
  let f (j : ι) := Classical.epsilon (fun t => b t j)
  let S := Finset.range (M+Fintype.card ι) \ (Finset.univ.image f)
  refine ⟨S, ?_, ?_⟩
  · have hc : (Finset.univ.image f).card ≤ Fintype.card ι := by
      simpa only [Finset.card_univ] using Finset.card_image_le (f := f) (s := Finset.univ)
    have he := Finset.le_card_sdiff (t := Finset.range (M + Fintype.card ι))
      (s := Finset.univ.image f)
    rw [Finset.card_range] at he
    exact le_trans (by omega) he
  · rintro t ht ⟨j,hj⟩
    apply (Finset.mem_sdiff.mp ht).2
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h
      (Classical.epsilon_spec (p := fun t => b t j) ⟨t,hj⟩) hj⟩

end Ratios

open Ratios

/-- There is a bounded multiplicative interval providing as many individually
isolated exponents as needed, at every sufficiently large absolute scale. -/
theorem rich_of_ratios {ι : Type} [Fintype ι] (a : ι → ℕ → ℕ) (r : ι → ℝ)
    (hm : ∀ i, StrictMono (a i)) (hr : ∀ i, 1 < r i)
    (ht : ∀ i, Tendsto (fun k => (a i (k+1):ℝ) / a i k) atTop (𝓝 (r i)))
    (hi : ∀ i j, i ≠ j → ∀ x y : ℕ, 0 < x → 0 < y → r i ^ x ≠ r j ^ y) :
    Rich a := by
  classical
  intro i M
  by_contra h
  have bad := not_exists.mp h
  have failure := fun z : ℕ =>
    frequently_atTop.mp (not_eventually.mp (bad ((z+1)*(z+1)))) 1
  choose N hN hfail using failure
  obtain ⟨k,hk,hx,hw⟩ := window (hm i) (ht i) N hN
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨S, hs, hg⟩ := enough M (Clash U a i N k)
    (fun {_ _ _} => clash_unique U a i N k r hm hr ht hi hU hN hx hk)
  have hgood : ∀ᶠ z in (U : Filter ℕ), ∀ t ∈ S,
      a i (k z+t) ≤ (z+1)*(z+1)*N z ∧
      ∀ v : ι × ℕ, v ≠ (i,k z+t) →
        N z ≤ Nat.dist (a i (k z+t)) (a v.1 v.2) := by
    apply (eventually_all_finset S).mpr
    intro t ht'
    exact ((hw t).filter_mono hU).and (no_clash U a i N k t (hg t ht'))
  obtain ⟨z,hz⟩ := hgood.exists
  apply hfail z
  refine ⟨S.image (fun t => k z + t), ?_, ?_⟩
  · rwa [Finset.card_image_of_injective S (fun _ _ h => Nat.add_left_cancel h)]
  · intro j hj
    obtain ⟨t,ht',rfl⟩ := Finset.mem_image.mp hj
    exact ⟨(Nat.le_mul_of_pos_left _ (Nat.succ_pos z)).trans
      ((hx z).trans ((hm i).monotone (Nat.le_add_right _ _))), hz t ht'⟩

end Jose
