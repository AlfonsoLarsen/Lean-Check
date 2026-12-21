module
public import Seam.Scale
public import Seam.Liouville
public import Seam.Isolate
public import Seam.CollisionBase

/-! Factor each term before adding contributions of equal weight. -/
@[expose] public section
open Filter Topology
namespace Seam
noncomputable section

variable {E : Subfield ℂ} {U : Ultrafilter ℕ} {u : ℕ → ℕ}
  {α : E} {a b J d W : ℕ}

lemma select_frame {f : ℕ → E} (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (h : ∃ᶠ k in atTop, f k ≠ 0) :
    ∃ U : Ultrafilter ℕ, Frame U u ∧ mk U f ≠ 0 := by
  let l := (atTop : Filter ℕ) ⊓ 𝓟 {k | f k ≠ 0}
  have : l.NeBot := frequently_iff_neBot.mp h
  let U := Ultrafilter.of l
  have hle : (U : Filter ℕ) ≤ l := Ultrafilter.of_le _
  refine ⟨U, ⟨hle.trans inf_le_left, hu, hp⟩, ?_⟩
  intro hf
  have hn : ∀ᶠ k in (U : Filter ℕ), f k ≠ 0 :=
    (show ∀ᶠ k in l, f k ≠ 0 from
      eventually_inf_principal.mpr (Eventually.of_forall fun _ hx => hx)).filter_mono hle
  obtain ⟨k,h1,h2⟩ := (hn.and (mk_eq.mp (hf.trans (map_zero (mk U)).symm))).exists
  exact h1 h2

variable [NumberField E]

lemma shifted_coeffs (g : Frame U u) (ha : α ≠ 0) (hb : 2 ≤ b)
    (hl : Tendsto (fun k => (u (k+1):ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    (hJ : 0 < J) (d : ℕ) (c : ℕ → ℕ → E)
    (hc : ∀ i, (Set.range fun k => c k i).Finite) :
    ∃ A : ℕ × ℕ → H U E, (∀ p, A p ∈ R g E) ∧
      ∀ p ∈ box J d, scale U α u (b^J) ^ wt a b J p * A p = mk U (summand α u c p) := by
  let A := fun p : ℕ × ℕ =>
    mk U (fun k => c (k+p.1) p.2) * (mk U (factor α u a b J p.1)) ^ p.2
  refine ⟨fun p => if p.1 ≤ J then A p else 0, ?_, ?_⟩
  · intro p
    dsimp only
    split
    · rename_i h
      have hfin : (Set.range fun k => c (k+p.1) p.2).Finite :=
        (hc p.2).subset (by rintro x ⟨k,rfl⟩; exact ⟨k+p.1,rfl⟩)
      exact mul_mem (finite_R g hfin) ((R g E).pow_mem (factor_R g ha hb hl hJ h) _)
    · exact (R g E).zero_mem
  intro p h
  have hj := (Finset.mem_range.mp (Finset.mem_product.mp h).1).le
  dsimp only
  rw [ite_eq_left hj]
  unfold scale A
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
  apply congrArg (mk U)
  funext k
  simp only [Pi.mul_apply, Pi.pow_apply, summand, factor, wt]
  rw [← pow_mul, show u k / b^J * (p.2 * (a^p.1 * b^(J-p.1))) =
    (a^p.1 * b^(J-p.1) * (u k / b^J)) * p.2 by ring, pow_mul,
    mul_left_comm, ← mul_pow, mul_div_cancel₀ _ (pow_ne_zero _ ha), ← pow_mul, Nat.mul_comm (u _)]

omit [NumberField E] in
lemma cluster_ne {c : ℕ → ℕ → E} {A : ℕ × ℕ → H U E}
    (he : ∀ p ∈ box J d, scale U α u (b^J) ^ wt a b J p * A p = mk U (summand α u c p))
    (hne : mk U (fun k => ∑ p ∈ (box J d).filter (fun p => wt a b J p = W),
      summand α u c p k) ≠ 0) :
    ∑ p ∈ (box J d).filter (fun p => wt a b J p = W), A p ≠ 0 := by
  let I := (box J d).filter (fun p => wt a b J p = W)
  intro hz
  apply hne
  have eq : (fun k => ∑ p ∈ I, summand α u c p k) = ∑ p ∈ I, summand α u c p := by
    funext k; rw [Finset.sum_apply]
  rw [eq, map_sum]
  have h : ∑ p ∈ I, mk U (summand α u c p) =
      scale U α u (b^J) ^ W * ∑ p ∈ I, A p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hp',hw⟩ := Finset.mem_filter.mp hp
    rw [← he p hp',hw]
  rw [h,show (∑ p ∈ I, A p) = 0 from hz, mul_zero]

end
end Seam
