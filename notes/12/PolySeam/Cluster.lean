module

public import PolySeam.Selection
public import PolySeam.Collect

@[expose] public section

/-! # Uniform isolation of a finite set of leading labels

We strengthen rigid selection by retaining every word with the selected
leading sum. At each stage the smallness condition for the next label
is imposed simultaneously on this finite set. Each resulting word is
rigid, including words that use different variables from the chosen one.
-/

namespace PolySeam
open Filter Topology

variable {ι : Type} {b : ℕ}

section Abstract
variable {w m : ι × ℤ → ℝ}

/-- A finite list of all representations of one leading weight, up to the
specified length bound, with the second-coordinate test valid at each. -/
private structure Fiber (w m : ι × ℤ → ℝ) (l : List (ι × ℤ))
    (F : Finset (List (ι × ℤ))) : Prop where
  mem_iff : ∀ v, v ∈ F ↔ v.length ≤ l.length ∧ (v.map w).sum = (l.map w).sum
  rigid : ∀ v ∈ F, Rigid w m v

private theorem Fiber.mem {l : List (ι × ℤ)} {F : Finset (List (ι × ℤ))}
    (hf : Fiber w m l F) : l ∈ F :=
  (hf.mem_iff l).mpr ⟨le_rfl, rfl⟩

private theorem rigid_of_perm {v t : List (ι × ℤ)} (ht : Rigid w m t)
    (h : v.Perm t) : Rigid w m v := by
  constructor
  · intro u hu hue
    rw [h.length_eq] at hu ⊢
    exact ht.full u hu (hue.trans (h.map w).sum_eq)
  · intro u hu hue hum
    rw [h.length_eq] at hu
    exact (ht.unique u hu (hue.trans (h.map w).sum_eq)
      (hum.trans (h.map m).sum_eq)).trans h.symm

private theorem Fiber.extend {l : List (ι × ℤ)} {F : Finset (List (ι × ℤ))}
    (hf : Fiber w m l F) (hw : ∀ x, 0 < w x)
    (hfin : ∀ a b : ℝ, 0 < a → {x | a ≤ w x ∧ w x ≤ b}.Finite)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, w x < δ → |m x| < ε)
    (hinj : Function.Injective (fun x => (w x, m x))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, w x < δ →
      ∃ G : Finset (List (ι × ℤ)), Fiber w m (x :: l) G := by
  classical
  obtain ⟨ρ, hρ, hpart⟩ := exact_weight_part_of_close hw hfin (l.length + 1) (l.map w).sum
  choose ε hε hcons using fun p : F =>
    (hf.rigid p p.property).cons_small hw hfin hsmall hinj
  obtain ⟨p₀, _, hmin⟩ := F.attach.exists_min_image ε
    (Finset.attach_nonempty_iff.mpr ⟨l, hf.mem⟩)
  refine ⟨min ρ (ε p₀), lt_min hρ (hε p₀), ?_⟩
  intro x hx
  have hX := hfin (w x) (w x) (hw x)
  let X := hX.toFinset
  have hXmem (y) : y ∈ X ↔ w y = w x := by
    rw [show X = hX.toFinset from rfl, hX.mem_toFinset]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  let G := F.biUnion (fun p => X.biUnion (fun y => (y :: p).permutations.toFinset))
  have hG (v) : v ∈ G ↔ ∃ p ∈ F, ∃ y, w y = w x ∧ v.Perm (y :: p) := by
    simp only [G, Finset.mem_biUnion, hXmem, List.mem_toFinset, List.mem_permutations]
  refine ⟨G, ?_, ?_⟩
  · intro v
    rw [hG]
    constructor
    · rintro ⟨p, hp, y, hy, hperm⟩
      obtain ⟨hlen, hsum⟩ := (hf.mem_iff p).mp hp
      rw [hperm.length_eq, (hperm.map w).sum_eq, List.length_cons, List.length_cons,
        List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hy, hsum]
      exact ⟨Nat.succ_le_succ hlen, rfl⟩
    · rintro ⟨hlen, hsum⟩
      have hnear : |(v.map w).sum - (l.map w).sum| < ρ := by
        rw [hsum, List.map_cons, List.sum_cons, add_sub_cancel_right, abs_of_pos (hw x)]
        exact (lt_min_iff.mp hx).1
      obtain ⟨p, r, hpr, hpw⟩ := hpart v hlen hnear
      rw [(hpr.map w).sum_eq, List.map_append, List.sum_append, hpw, List.map_cons,
        List.sum_cons, add_comm (w x)] at hsum
      have hrw := add_left_cancel hsum
      have hrpos : 0 < r.length := by
        by_contra! hr
        have hnil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hr)
        simp [hnil] at hrw
        exact (hw x).ne hrw
      rw [hpr.length_eq, List.length_append, List.length_cons] at hlen
      have hple : p.length ≤ l.length := by omega
      have hpeq := (hf.rigid l hf.mem).full p hple hpw
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (show r.length = 1 by omega)
      exact ⟨p, (hf.mem_iff p).mpr ⟨hple, hpw⟩, y, by simpa using hrw,
        hpr.trans List.perm_append_comm⟩
  · intro v hv
    obtain ⟨p, hp, y, hy, hperm⟩ := (hG v).mp hv
    apply rigid_of_perm _ hperm
    apply hcons ⟨p,hp⟩
    rw [hy]
    exact lt_of_lt_of_le (lt_min_iff.mp hx).2 (hmin _ (Finset.mem_attach _ _))

private theorem select_fiber (hw : ∀ x, 0 < w x)
    (hfin : ∀ a b : ℝ, 0 < a → {x | a ≤ w x ∧ w x ≤ b}.Finite)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, w x < δ → |m x| < ε)
    (harb : ∀ i : ι, ∀ ε : ℝ, 0 < ε → ∃ k : ℤ, w (i,k) < ε)
    (hinj : Function.Injective (fun x => (w x, m x))) (t : List ι) :
    ∃ (l : List (ι × ℤ)) (F : Finset (List (ι × ℤ))), l.map Prod.fst = t ∧ Fiber w m l F := by
  classical
  induction t with
  | nil =>
    refine ⟨[], {[]}, rfl, ?_, ?_⟩
    · intro v
      cases v <;> simp
    · intro v hv
      have hnil := Finset.mem_singleton.mp hv
      subst v
      constructor
      · intro u hu _
        exact Nat.eq_zero_of_le_zero hu
      · intro u hu _ _
        rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu)]
  | cons i t ih =>
    obtain ⟨l, F, hl, hf⟩ := ih
    obtain ⟨δ, hδ, hext⟩ := hf.extend hw hfin hsmall hinj
    obtain ⟨k, hk⟩ := harb i δ hδ
    obtain ⟨G, hG⟩ := hext (i,k) hk
    exact ⟨(i,k) :: l, G, by simp [hl], hG⟩

end Abstract

/-- A competitor at vanishing relative distance has, along an ultrafilter,
a fixed list of leading labels. Full length leaves no entries to discard. -/
private theorem Fiber.window [Fintype ι] (S : ι → Stream b) (hb : 1 < b)
    {l : List (ι × ℤ)} {F : Finset (List (ι × ℤ))}
    (hf : Fiber (weight S) (correction S) l F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ v : List (ι × ℕ), v.length ≤ l.length →
      |(cost S v : ℝ) - target S l n| < δ * radixScale b n → ∃ u ∈ F, v = realize S n u := by
  by_contra h
  have bad (k : ℕ) : ∃ n ≥ k + 1, ∃ v : List (ι × ℕ), v.length ≤ l.length ∧
      |(cost S v : ℝ) - target S l n| < 1 / ((k : ℝ) + 1) * radixScale b n ∧
      ¬ ∃ u ∈ F, v = realize S n u := by
    by_contra hk
    apply h
    refine ⟨1 / ((k : ℝ) + 1), by positivity, eventually_atTop.mpr ⟨k + 1, ?_⟩⟩
    intro n hn v hv hclose
    by_contra hbad
    exact hk ⟨n, hn, v, hv, hclose, hbad⟩
  choose N hn v hv hclose hbad using bad
  let U := hyperfilter ℕ
  have hN : Tendsto N U atTop :=
    (tendsto_atTop_mono (fun k => (Nat.le_succ k).trans (hn k)) tendsto_id).mono_left
      Nat.hyperfilter_le_atTop
  have hz : Tendsto (fun j => ((cost S (v j) : ℝ) - target S l (N j)) /
      radixScale b (N j)) U (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    have hlim : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) U (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
    apply squeeze_zero (fun _ => abs_nonneg _) _ hlim
    intro j
    have hn' : 0 < N j := (Nat.succ_pos j).trans_le (hn j)
    have hs : 0 < radixScale b (N j) := by unfold radixScale; positivity
    rw [abs_div, abs_of_pos hs]
    exact ((div_lt_iff₀ hs).mpr (hclose j)).le
  have hprim : Tendsto (fun j => (cost S (v j) : ℝ) / radixScale b (N j)) U
      (𝓝 (l.map (weight S)).sum) := by
    have hp := hz.add ((target_first S hb l).comp hN)
    rw [zero_add] at hp
    exact hp.congr' (.of_forall fun j => by simp only [Function.comp_apply, sub_div,
      sub_add_cancel])
  obtain ⟨u, hu, hsub⟩ := collect_words S hb U N hN _ l.length v (.of_forall hv)
    ((hprim.eventually_lt_const (lt_add_one _)).mono fun _ hlt => hlt.le)
  have heq := tendsto_nhds_unique hu hprim
  obtain ⟨j, hj⟩ := hsub.exists
  have hle : u.length ≤ l.length := by simpa [realize] using hj.length_le.trans (hv j)
  have hlen := (hf.rigid l hf.mem).full u hle heq
  apply hbad j
  exact ⟨u, (hf.mem_iff u).mpr ⟨hle, heq⟩,
    (hj.eq_of_length_le (by simpa [realize, hlen] using hv j)).symm⟩

/-- Select a target and a finite set of words that exhausts an entire
relative neighborhood of it. Every word in the set is rigid and has the
same leading weight and the full number of factors. -/
theorem select_cluster [Fintype ι] (S : ι → Stream b) (hb : 1 < b)
    (hinj : Function.Injective (fun x => (weight S x, correction S x))) (t : List ι) :
    ∃ (l : List (ι × ℤ)) (F : Finset (List (ι × ℤ))) (δ : ℝ), 0 < δ ∧
      l.map Prod.fst = t ∧ l ∈ F ∧
      (∀ v ∈ F, (v.map (weight S)).sum = (l.map (weight S)).sum ∧
        v.length = t.length ∧ Rigid (weight S) (correction S) v) ∧
      ∀ᶠ n : ℕ in atTop, ∀ v : List (ι × ℕ), v.length ≤ t.length →
        |(cost S v : ℝ) - target S l n| < δ * radixScale b n →
        ∃ u ∈ F, v = realize S n u := by
  obtain ⟨l, F, hl, hf⟩ := select_fiber (fun x => (S x.1).pos x.2)
    (weight_locally_finite S) (correction_small S)
    (fun i _ hε => ((S i).small.eventually_lt_const hε).exists) hinj t
  obtain ⟨δ, hδ, hwin⟩ := hf.window S hb
  have hlen : l.length = t.length := by rw [← hl, List.length_map]
  refine ⟨l, F, δ, hδ, hl, hf.mem, ?_, by rwa [← hlen]⟩
  intro v hv
  obtain ⟨hvlen, hveq⟩ := (hf.mem_iff v).mp hv
  exact ⟨hveq, ((hf.rigid l hf.mem).full v hvlen hveq).trans hlen, hf.rigid v hv⟩

end PolySeam
