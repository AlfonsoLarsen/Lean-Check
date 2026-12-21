module
public import Jose.RichAux

@[expose] public section

open Filter Topology

namespace Jose.Ratios

variable {ι : Type} (U : Ultrafilter ℕ) (a : ι → ℕ → ℕ) (i : ι)
    (N k : ℕ → ℕ)

/-- A nearby exponent at the fixed offset t, contributed by group j. -/
def Clash (t : ℕ) (j : ι) : Prop :=
  ∃ v : ℕ → ℕ, ∀ᶠ z in (U : Filter ℕ), (j, v z) ≠ (i, k z+t) ∧
    Nat.dist (a i (k z+t)) (a j (v z)) < N z

lemma no_clash [Finite ι] (t : ℕ) (h : ¬ ∃ j, Clash U a i N k t j) :
    ∀ᶠ z in (U : Filter ℕ), ∀ v : ι × ℕ, v ≠ (i, k z + t) →
      N z ≤ Nat.dist (a i (k z + t)) (a v.1 v.2) := by
  suffices ∀ᶠ z in (U : Filter ℕ), ∀ j m, (j, m) ≠ (i, k z+t) →
      N z ≤ Nat.dist (a i (k z+t)) (a j m) by
    filter_upwards [this] with z hz
    rintro ⟨j,m⟩
    exact hz j m
  apply eventually_all.mpr
  intro j
  by_contra hne
  have hbad : ∀ᶠ z in (U : Filter ℕ), ∃ m, (j,m) ≠ (i,k z+t) ∧
      Nat.dist (a i (k z+t)) (a j m) < N z := by
    have h' := Ultrafilter.eventually_not.mpr hne
    filter_upwards [h'] with z hz
    push Not at hz
    exact hz
  classical
  let ok := fun z m => (j,m) ≠ (i,k z+t) ∧ Nat.dist (a i (k z+t)) (a j m) < N z
  apply h
  refine ⟨j, fun z => Classical.epsilon (ok z), ?_⟩
  filter_upwards [hbad] with z hz
  exact Classical.epsilon_spec (p := ok z) hz

/-- Each group different from i can prevent at most one fixed offset. -/
lemma clash_unique (r : ι → ℝ)
    (hm : ∀ i, StrictMono (a i)) (hr : ∀ i, 1 < r i)
    (ht : ∀ i, Tendsto (fun k => (a i (k+1):ℝ) / a i k) atTop (𝓝 (r i)))
    (hi : ∀ i j, i ≠ j → ∀ x y : ℕ, 0 < x → 0 < y → r i ^ x ≠ r j ^ y)
    (hU : (U : Filter ℕ) ≤ atTop) (hN : ∀ z, 0 < N z)
    (hx : ∀ z, (z+1)*N z ≤ a i (k z))
    (hk : Tendsto k atTop atTop) {j : ι} {t t' : ℕ}
    (hw : Clash U a i N k t j) (hw' : Clash U a i N k t' j) : t = t' := by
  have witness {s : ℕ} (hs : Clash U a i N k s j) :
      ∃ v : ℕ → ℕ, Tendsto v (U : Filter ℕ) atTop ∧
        Tendsto (fun z => (a j (v z) : ℝ) / a i (k z)) (U : Filter ℕ)
          (𝓝 (r i ^ s)) ∧ i ≠ j := by
    obtain ⟨v,hv⟩ := hs
    have hvs := hv.mono (fun _ h => h.2)
    have hsx (z) : (z+1)*N z ≤ a i (k z+s) :=
      (hx z).trans ((hm i).monotone (Nat.le_add_right _ _))
    have hvtop := near_index_atTop hU hN (hm j) hsx hvs
    have hvdiv := ratio_near hU hN hsx hvs
    refine ⟨v, hvtop, ?_, ?_⟩
    · have hprod := hvdiv.mul (((shiftRatio (hm i) (ht i) s).comp hk).mono_left hU)
      rw [one_mul] at hprod
      refine hprod.congr' (Eventually.of_forall fun z => ?_)
      have hp : 0 < (a i (k z+s) : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (hN z)) (hsx z))
      exact div_mul_div_cancel₀ hp.ne'
    · intro he
      subst j
      have hs' := ((tendsto_add_atTop_nat s).comp hk).mono_left hU
      have heq := eq_of_limit_one (hm i) (hr i) (ht i) hs' hvtop hvdiv
      obtain ⟨z,heq',hne,_⟩ := (heq.and hv).exists
      exact hne (Prod.ext rfl heq'.symm)
  have ordered {s s' : ℕ} (hlt : s < s')
      (hs : Clash U a i N k s j) (hs' : Clash U a i N k s' j) : False := by
    obtain ⟨v, hvtop, hvs, hij⟩ := witness hs
    obtain ⟨w, _, hws, _⟩ := witness hs'
    have hp : 0 < r i := lt_trans zero_lt_one (hr i)
    have hlim : Tendsto (fun z => (a j (w z) : ℝ) / a j (v z)) (U : Filter ℕ)
        (𝓝 (r i ^ (s'-s))) := by
      rw [pow_sub₀ _ hp.ne' hlt.le]
      refine (hws.div hvs (pow_pos hp _).ne').congr' (Eventually.of_forall fun z => ?_)
      have hpos : 0 < (a i (k z) : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (hN z)) (hx z))
      exact div_div_div_cancel_right₀ hpos.ne' _ _
    obtain ⟨d,hd,he⟩ := power_of_limit (hm j) (hr j) (ht j) hvtop
      (one_lt_pow₀ (hr i) (Nat.sub_ne_zero_of_lt hlt)) hlim
    exact hi i j hij (s'-s) d (Nat.sub_pos_of_lt hlt) hd he.symm
  exact le_antisymm (le_of_not_gt (fun h => ordered h hw' hw))
    (le_of_not_gt (fun h => ordered h hw hw'))

end Jose.Ratios
