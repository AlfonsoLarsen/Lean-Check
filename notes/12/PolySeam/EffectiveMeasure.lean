module
public import PolySeam.EffectiveRelative
public import PolySeam.EffectiveGeometry
public import PolySeam.EffectiveBounds
public import PolySeam.EffectiveCuts
public import PolySeam.EffectiveScale
public import PolySeam.EffectiveTransfer

@[expose] public section
/-! # One exponent for every support and coefficient vector

The code stores only the data needed to evaluate the bound. It can be
printed even when expanding the final integer is prohibitively expensive.
-/
namespace PolySeam.Effective
open Finset

/-- Radix, degree cap, number of variables, stream bound, certificate
precision, offset radius and an upper bound on the group size. -/
structure Code where
  b : ℕ
  D : ℕ
  r : ℕ
  B : ℕ
  L : ℕ
  R : ℕ
  J : ℕ
  deriving Repr, DecidableEq

def Code.start (c : Code) : ℕ :=
  let N := geoN c.B c.D c.L c.R
  max N (max (forceThreshold c.B c.D c.L c.r)
    (effectiveCutThreshold c.J (geoA c.B c.D c.R) (geoC c.B c.D c.L) c.L N))

def Code.streamK (c : Code) : ℕ := scaleK c.b c.L (c.J^2 + 1) c.L c.start

def Code.value (c : Code) : ℕ := transferK c.B c.D c.streamK

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b B D L R : ℕ}
  {S : ι → Stream b} {a : Oracle ι}

def codeAt (ι : Type) [Fintype ι] [DecidableEq ι] (b B D L R : ℕ) : Code :=
  ⟨b,D,Fintype.card ι,B,L,R,(box (ι := ι) R D).card⟩

theorem stream_bound (h : Data S B) (ha : Correct (weight S) (correction S) a)
    (hc : check a D L R) (hR : Covers S D L R)
    (s : Finset (List ι)) (hs : s.Nonempty)
    (hperm : ∀ t ∈ s, ∀ u ∈ s, t.Perm u → t = u)
    (hq : ∀ t ∈ s, t.length ≤ D) (hcard : s.card ≤ B)
    (p : List ι → ℤ) (H : ℝ) (hH : 2 ≤ H) (hp : ∀ t ∈ s, p t ≠ 0)
    (hsize : ∀ t ∈ s, |(p t : ℝ)| ≤ H) :
    1 < |∑ t ∈ s, (p t : ℝ) * (t.map (fun i => (S i).x)).prod| *
      H ^ (codeAt ι b B D L R).streamK := by
  obtain ⟨t,ht,hmax⟩ := s.exists_max_image List.length hs
  obtain ⟨l,G,hg⟩ := check_sound ha hc (hq _ ht)
  let F := present G s
  let c := codeAt ι b B D L R
  have hL := hc.1
  have hL' : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hF : F.Nonempty := ⟨l,mem_filter.mpr ⟨hg.member,by rw [hg.anchor]; exact ht⟩⟩
  have hf (u) (hu : u ∈ F) : u ∈ G ∧ u.map Prod.fst ∈ s := mem_filter.mp hu
  have hsub : F.card ≤ c.J := (card_filter_le _ _).trans hg.card
  have hmem : ∀ u ∈ F, u.map Prod.fst ∈ s ∧ u.length = t.length ∧
      ∀ v ∈ F, (v.map (correction S)).sum = (u.map (correction S)).sum → v.Perm u := by
    intro u hu
    refine ⟨(hf _ hu).2, (hg.full _ (hf _ hu).1).1, ?_⟩
    intro v hv he
    refine (hg.secondary u (hf _ hu).1 v (hf _ hv).1).resolve_right ?_
    rw [he,sub_self,abs_zero]
    exact not_le.mpr (by positivity)
  have hw (u) (hu : u ∈ F) := (hg.full _ (hf _ hu).1).2.2
  have hcut := effective_group_cuts S h.hb s hperm F t.length hF hmem
    (fun u hu v hv => (hw u hu).trans (hw v hv).symm) c.J (geoA B D R)
    (geoC B D L) L (geoN B D L R) hsub (geoC_pos ..) hL
  have hsep : ∀ u ∈ F, ∀ v ∈ F, (u.map (correction S)).sum ≠ (v.map (correction S)).sum →
      1 / (L:ℝ) ≤ |(u.map (correction S)).sum - (v.map (correction S)).sum| := by
    intro u hu v hv hne
    rcases hg.secondary v (hf _ hv).1 u (hf _ hu).1 with he | he
    · exact False.elim (hne (he.map _).sum_eq)
    exact (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 30) hL'.le).trans he
  have hlen (u) (hu : u ∈ F) := (hmem _ hu).2.1.le.trans (hq _ ht)
  have hbox (u) (hu : u ∈ F) := (hg.full _ (hf _ hu).1).2.1
  have hnon := hcut hsep
    (fun _ hn u hu => (geometry h hL hR hn).err u (hlen _ hu) (hbox _ hu))
    (fun _ hn u hu => (geometry h hL hR hn).amp u (hlen _ hu) (hbox _ hu))
  by_contra! hsmall
  obtain ⟨n,hn,hscale⟩ := effective_scale h.hb hL (c.J^2+1) L c.start H hH
  obtain ⟨i,hi⟩ := hnon n (le_trans (le_max_right _ _) ((le_max_right _ _).trans hn)) p hp
  apply hi
  have hn' := hn.trans (Nat.le_add_right n i.val)
  have hgeom := geometry h hL hR ((le_max_left _ _).trans hn')
  exact effective_force S h.hb h.streams hL
    ((le_max_left _ _).trans ((le_max_right _ _).trans hn')) hgeom.len s hcard hq F
    (effective_relative hL hgeom s (hq _ ht) hmax hg) p
    (fun u hu => (hsize _ hu).trans (hscale i).1)
    ((mul_le_mul_of_nonneg_left (hscale i).2 (abs_nonneg _)).trans hsmall)

end PolySeam.Effective

#print axioms PolySeam.Effective.stream_bound

