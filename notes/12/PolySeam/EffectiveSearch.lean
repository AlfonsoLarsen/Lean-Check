module

public import PolySeam.Selection
public import PolySeam.Collect

@[expose] public section

namespace PolySeam.Effective
open Filter Topology Finset

variable {ι : Type} {b : ℕ}

section Abstract
variable {w m : ι × ℤ → ℝ}

/-- A finite list of all representations of one leading weight, up to the
specified length bound, with the second-coordinate test valid at each. -/
private structure Fiber (w m : ι × ℤ → ℝ) (l : List (ι × ℤ))
    (F : Finset (List (ι × ℤ))) : Prop where
  mem_iff : ∀ v, v ∈ F ↔ v.length ≤ l.length ∧ (v.map w).sum = (l.map w).sum
  matched : ∀ v ∈ F, (v.map w).Perm (l.map w)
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
  refine ⟨G, ?_, ?_, ?_⟩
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
    apply (hperm.map w).trans
    rw [List.map_cons, List.map_cons, hy]
    exact List.Perm.cons _ (hf.matched _ hp)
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
    refine ⟨[], {[]}, rfl, ?_, ?_, ?_⟩
    · intro v
      cases v <;> simp
    · intro v hv
      rw [Finset.mem_singleton.mp hv]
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

/-- A finite enumeration including shorter competitors and the empty list. -/
def tuples {α : Type} [DecidableEq α] (s : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => insert [] ((s ×ˢ tuples s n).image fun p => p.1 :: p.2)

theorem mem_tuples {α : Type} [DecidableEq α] {s : Finset α} {n : ℕ} {v : List α} :
    v ∈ tuples s n ↔ v.length ≤ n ∧ ∀ x ∈ v, x ∈ s := by
  induction n generalizing v with
  | zero => cases v <;> simp [tuples]
  | succ n ih =>
    cases v with
    | nil => simp [tuples]
    | cons x xs =>
      simp only [tuples, mem_insert, List.cons_ne_nil, false_or, mem_image, Prod.exists,
        mem_product, List.cons.injEq, List.length_cons, Nat.succ_le_succ_iff, List.forall_mem_cons]
      constructor
      · rintro ⟨_,_,⟨hx,ht⟩,rfl,rfl⟩
        exact ⟨(ih.mp ht).1,hx,(ih.mp ht).2⟩
      · rintro ⟨hl,hx,ht⟩
        exact ⟨x,xs,⟨hx,ih.mpr ⟨hl,ht⟩⟩,rfl,rfl⟩

def box [Fintype ι] [DecidableEq ι] (R D : ℕ) : Finset (List (ι × ℤ)) :=
  tuples (univ ×ˢ Icc (-(R : ℤ)) R) D

theorem mem_box [Fintype ι] [DecidableEq ι] {R D : ℕ} {v : List (ι × ℤ)} :
    v ∈ box R D ↔ v.length ≤ D ∧ ∀ x ∈ v, x.2.natAbs ≤ R := by
  simp only [box, mem_tuples, mem_product, mem_univ, true_and, mem_Icc]
  refine and_congr_right fun _ => forall_congr' fun x => forall_congr' fun _ => ?_
  omega

/-- The classifier makes only exact equality tests of single weights and
rational approximations to sums. -/
structure Oracle (ι : Type) where
  same : ι × ℤ → ι × ℤ → Bool
  w : ℕ → List (ι × ℤ) → ℚ
  m : ℕ → List (ι × ℤ) → ℚ

variable {w m : ι × ℤ → ℝ} {a : Oracle ι}

structure Correct (w m : ι × ℤ → ℝ) (a : Oracle ι) : Prop where
  same : ∀ x y, a.same x y = true ↔ w x = w y
  w : ∀ k u, |(u.map (w)).sum - (a.w k u : ℝ)| ≤ (u.length : ℝ) / ((k:ℝ)+1)
  m : ∀ k u, |(u.map (m)).sum - (a.m k u : ℝ)| ≤ (u.length : ℝ) / ((k:ℝ)+1)

def matchList (a : Oracle ι) : List (ι × ℤ) → List (ι × ℤ) → Bool
  | [], [] => true
  | x::xs, y::ys => a.same x y && matchList a xs ys
  | _, _ => false

theorem matchList_iff (ha : Correct w m a) (x y : List (ι × ℤ)) :
    matchList a x y = true ↔ x.map (w) = y.map (w) := by
  induction x generalizing y with
  | nil => cases y <;> simp [matchList]
  | cons x xs ih => cases y <;> simp [matchList, ha.same, ih]

def matchesW (a : Oracle ι) (x y : List (ι × ℤ)) : Bool :=
  y.permutations.any (matchList a x)

theorem matchesW_iff (ha : Correct w m a) (x y : List (ι × ℤ)) :
    matchesW a x y = true ↔ (x.map (w)).Perm (y.map (w)) := by
  simp only [matchesW, List.any_eq_true, List.mem_permutations, matchList_iff ha]
  rw [← show Relation.Comp (· = List.map (w) ·) List.Perm
    (x.map (w)) y = _ from congrFun (congrFun (List.eq_map_comp_perm (w)) _) _]
  exact exists_congr fun _ => and_comm

variable [Fintype ι] [DecidableEq ι]

def pass (a : Oracle ι) (D z R : ℕ) (t : List ι) (l : List (ι × ℤ)) : Prop :=
  l.map Prod.fst = t ∧ a.w z l + D + 20 ≤ (z : ℚ) ∧
  (∀ v ∈ box R t.length, matchesW a v l = true ∨
    (30 + 2 * D : ℚ) / z ≤ |a.w z v - a.w z l|) ∧
  ∀ u ∈ box R t.length, matchesW a u l = true →
  ∀ v ∈ box R t.length, matchesW a v l = true →
    v.Perm u ∨ (30 + 2 * D : ℚ) / z ≤ |a.m z v - a.m z u|

instance (a : Oracle ι) (D z R : ℕ) (t : List ι) (l : List (ι × ℤ)) :
    Decidable (pass a D z R t l) := by unfold pass; infer_instance

def check (a : Oracle ι) (D z R : ℕ) : Prop :=
  1 ≤ z ∧ ∀ t ∈ tuples univ D, ∃ l ∈ box R t.length, pass a D z R t l

instance (a : Oracle ι) (D z R : ℕ) : Decidable (check a D z R) := by
  unfold check; infer_instance

omit [Fintype ι] [DecidableEq ι] in
private theorem err {z D : ℕ} {u : List (ι × ℤ)} {x : ℝ} {y : ℚ} (hz : 1 ≤ z)
    (hu : u.length ≤ D) (he : |x - (y:ℝ)| ≤ (u.length : ℝ) / ((z:ℝ)+1)) :
    |x - (y:ℝ)| ≤ (D:ℝ) / z := by
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast hz
  exact he.trans (div_le_div₀ (by positivity) (by exact_mod_cast hu) (by linarith) (by linarith))

private theorem check_gap {D z : ℕ} {x y : ℝ} {u v : ℚ} (_hz : 1 ≤ z)
    (hx : |x - (u:ℝ)| ≤ (D:ℝ) / z) (hy : |y - (v:ℝ)| ≤ (D:ℝ) / z) :
    (|x-y| ≥ (30+4*(D:ℝ))/z → (30+2*D:ℚ)/z ≤ |u-v|) ∧
    ((30+2*D:ℚ)/z ≤ |u-v| → (30:ℝ)/z ≤ |x-y|) := by
  have h₁ := abs_sub_le x u y
  have h₂ := abs_sub_le (u:ℝ) v y
  rw [abs_sub_comm (v:ℝ) y] at h₂
  have h₃ := abs_sub_le (u:ℝ) x v
  rw [abs_sub_comm _ x] at h₃
  have h₄ := abs_sub_le x y v
  constructor
  · intro h
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    rw [add_div, mul_div_assoc] at h ⊢
    linarith
  · intro h
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    rw [add_div, mul_div_assoc] at h'
    linarith

private theorem eventually_gap (D : ℕ) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ z : ℕ in atTop, (30+4*(D:ℝ))/z ≤ x := by
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((30+4*(D:ℝ))/x))] with z hz h
  exact (div_le_iff₀ (by exact_mod_cast (show 0 < z by omega) : (0:ℝ) < z)).mpr
    (by rw [mul_comm x]; exact (div_le_iff₀ hx).mp h)

omit [Fintype ι] [DecidableEq ι] in
private theorem isolate
    (hw : ∀ x, 0 < w x)
    (hfin : ∀ a b : ℝ, 0 < a → {x | a ≤ w x ∧ w x ≤ b}.Finite)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, w x < δ → |m x| < ε)
    (harb : ∀ i : ι, ∀ ε : ℝ, 0 < ε → ∃ k : ℤ, w (i,k) < ε)
    (hinj : Function.Injective (fun x => (w x, m x))) (t : List ι) :
    ∃ (l : List (ι × ℤ)) (F : Finset (List (ι × ℤ))) (δ : ℝ), 0 < δ ∧
      l.map Prod.fst = t ∧ Fiber (w) (m) l F ∧
      ∀ v : List (ι × ℤ), v.length ≤ l.length →
        |(v.map (w)).sum - (l.map (w)).sum| < δ → v ∈ F := by
  obtain ⟨l, F, hl, hf⟩ := select_fiber hw hfin hsmall harb hinj t
  obtain ⟨δ, hδ, hp⟩ := exact_weight_part_of_close hw hfin l.length (l.map w).sum
  refine ⟨l,F,δ,hδ,hl,hf,?_⟩
  intro v hv h
  obtain ⟨p,r,he,hpw⟩ := hp v hv h
  have hlen := he.length_eq
  rw [List.length_append] at hlen
  have hpfull := (hf.rigid l hf.mem).full p (by omega) hpw
  have hr := List.length_eq_zero_iff.mp (show r.length = 0 by omega)
  apply (hf.mem_iff _).mpr
  rw [hr,List.append_nil] at he
  exact ⟨hv,(he.map _).sum_eq.trans hpw⟩

/-- The search radius may grow along with the desired precision. The
termination argument gives a gap against *all* shorter competing words,
not just those in a previously fixed box. -/
theorem check_eventually (ha : Correct w m a)
    (hw : ∀ x, 0 < w x)
    (hfin : ∀ a b : ℝ, 0 < a → {x | a ≤ w x ∧ w x ≤ b}.Finite)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, w x < δ → |m x| < ε)
    (harb : ∀ i : ι, ∀ ε : ℝ, 0 < ε → ∃ k : ℤ, w (i,k) < ε)
    (hinj : Function.Injective (fun x => (w x, m x)))
    (D : ℕ) (R : ℕ → ℕ) (hr : Tendsto R atTop atTop) :
    ∀ᶠ z : ℕ in atTop, check a D z (R z) := by
  unfold check
  apply (eventually_ge_atTop 1).and
  apply (eventually_all_finset _).mpr
  intro t ht
  have htD := (mem_tuples.mp ht).1
  obtain ⟨l,F,δ,hδ,hl,hf,hgap⟩ := isolate hw hfin hsmall harb hinj t
  have hlen : l.length = t.length := by rw [← hl,List.length_map]
  have hsec : ∀ᶠ z : ℕ in atTop, ∀ u ∈ F, ∀ v ∈ F, (v.Perm u) ∨
      (30+4*(D:ℝ))/z ≤ |(v.map (m)).sum - (u.map (m)).sum| := by
    refine (eventually_all_finset _).mpr fun u hu => (eventually_all_finset _).mpr fun v hv => ?_
    by_cases hp : v.Perm u
    · exact .of_forall fun _ => Or.inl hp
    have hne : (v.map (m)).sum ≠ (u.map (m)).sum := by
      intro he
      obtain ⟨hvlen,hvsum⟩ := (hf.mem_iff v).mp hv
      obtain ⟨hulen,husum⟩ := (hf.mem_iff u).mp hu
      have heq := (hf.rigid _ hf.mem).full u hulen husum
      exact hp ((hf.rigid _ hu).unique v (hvlen.trans_eq heq.symm) (hvsum.trans husum.symm) he)
    exact (eventually_gap D (abs_pos.mpr (sub_ne_zero.mpr hne))).mono fun _ => Or.inr
  filter_upwards [eventually_ge_atTop 1, hr.eventually (eventually_ge_atTop (l.toFinset.sup (fun x => x.2.natAbs))),
    eventually_gap D hδ, hsec, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((l.map (w)).sum + 2*(D:ℝ) + 20))] with z hz hzR hzδ hzm hzw
  have hlw := err hz (hlen.le.trans htD) (ha.w z l)
  refine ⟨l,mem_box.mpr ⟨hlen.le,fun x hx =>
    (Finset.le_sup (f := fun x : ι × ℤ => x.2.natAbs) (List.mem_toFinset.mpr hx)).trans
      hzR⟩,hl,?_,?_,?_⟩
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    have h₁ : (1:ℝ) ≤ z := by exact_mod_cast hz
    have h₂ := div_le_self (Nat.cast_nonneg D : (0:ℝ) ≤ D) h₁
    linarith [(abs_le.mp hlw).1]
  · intro v hv
    have hvlen := (mem_box.mp hv).1
    by_cases h : v ∈ F
    · exact Or.inl ((matchesW_iff ha _ _).mpr (hf.matched v h))
    exact Or.inr ((check_gap hz (err hz (hvlen.trans htD) (ha.w z v)) hlw).1
      (hzδ.trans (le_of_not_gt fun hlt => h (hgap v (hvlen.trans_eq hlen.symm) hlt))))
  · intro u hu hu' v hv hv'
    have huf := (hf.mem_iff u).mpr ⟨(mem_box.mp hu).1.trans_eq hlen.symm,
      ((matchesW_iff ha _ _).mp hu').sum_eq⟩
    have hvf := (hf.mem_iff v).mpr ⟨(mem_box.mp hv).1.trans_eq hlen.symm,
      ((matchesW_iff ha _ _).mp hv').sum_eq⟩
    exact (hzm u huf v hvf).imp_right (check_gap hz
      (err hz ((mem_box.mp hv).1.trans htD) (ha.m z v))
      (err hz ((mem_box.mp hu).1.trans htD) (ha.m z u))).1


variable {S : ι → Stream b}

/-- A successful rational test supplies all local comparisons used later. -/
structure Group (S : ι → Stream b) (D L R : ℕ) (t : List ι)
    (l : List (ι × ℤ)) (G : Finset (List (ι × ℤ))) : Prop where
  anchor : l.map Prod.fst = t
  member : l ∈ G
  top : (l.map (weight S)).sum + 20 ≤ (L:ℝ)
  full : ∀ u ∈ G, u.length = t.length ∧ (∀ x ∈ u, x.2.natAbs ≤ R) ∧
    (u.map (weight S)).sum = (l.map (weight S)).sum
  primary : ∀ v ∈ box R t.length, v ∉ G →
    (30:ℝ)/L ≤ |(v.map (weight S)).sum - (l.map (weight S)).sum|
  secondary : ∀ u ∈ G, ∀ v ∈ G, v.Perm u ∨
    (30:ℝ)/L ≤ |(v.map (correction S)).sum - (u.map (correction S)).sum|
  card : G.card ≤ (box (ι := ι) R D).card

theorem check_sound (ha : Correct (weight S) (correction S) a) {D z R : ℕ} (hc : check a D z R)
    {t : List ι} (ht : t.length ≤ D) :
    ∃ l G, Group S D z R t l G := by
  obtain ⟨hz,hc⟩ := hc
  obtain ⟨l,hl,he,htop,hpri,hsec⟩ := hc t (mem_tuples.mpr ⟨ht,fun _ _ => mem_univ _⟩)
  have hlen : l.length = t.length := by rw [← he,List.length_map]
  let G := (box (ι := ι) R t.length).filter (fun v => matchesW a v l = true)
  have hlw := err hz (hlen.le.trans ht) (ha.w z l)
  refine ⟨l,G,he,mem_filter.mpr ⟨hl,(matchesW_iff ha _ _).mpr (List.Perm.refl _)⟩,
    ?_,?_,?_,?_,?_⟩
  · have h' := (Rat.cast_le (K := ℝ)).mpr htop
    push_cast at h'
    have h₁ : (1:ℝ) ≤ z := by exact_mod_cast hz
    have h₂ := div_le_self (Nat.cast_nonneg D : (0:ℝ) ≤ D) h₁
    linarith [(abs_le.mp hlw).2]
  · intro u hu
    obtain ⟨hu,huw⟩ := mem_filter.mp hu
    have hp := (matchesW_iff ha _ _).mp huw
    exact ⟨by simpa only [List.length_map,hlen] using hp.length_eq,(mem_box.mp hu).2,hp.sum_eq⟩
  · intro v hv hn
    exact (check_gap hz (err hz ((mem_box.mp hv).1.trans ht) (ha.w z v)) hlw).2
      ((hpri v hv).resolve_left (fun h => hn (mem_filter.mpr ⟨hv,h⟩)))
  · intro u hu v hv
    obtain ⟨hu,huw⟩ := mem_filter.mp hu
    obtain ⟨hv,hvw⟩ := mem_filter.mp hv
    exact (hsec u hu huw v hv hvw).imp_right (check_gap hz
      (err hz ((mem_box.mp hv).1.trans ht) (ha.m z v))
      (err hz ((mem_box.mp hu).1.trans ht) (ha.m z u))).2
  · apply card_le_card
    intro u hu
    obtain ⟨hlen,hb⟩ := mem_box.mp (mem_filter.mp hu).1
    exact mem_box.mpr ⟨hlen.trans ht,hb⟩

end PolySeam.Effective

#print axioms PolySeam.Effective.check_eventually
#print axioms PolySeam.Effective.check_sound

