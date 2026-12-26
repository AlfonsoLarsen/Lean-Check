module

public import PolySeam.Collect
public import PolySeam.Rigidity

@[expose] public section

/-! # Isolation to any fixed polynomial precision -/
noncomputable section
namespace PolySeam
open Filter Topology

variable {ι : Type} {b : ℕ} (S : ι → Stream b)

private theorem norm_close (hb : 1 < b) (e : ℕ) (U : Ultrafilter ℕ)
    (N : ℕ → ℕ) (hN : Tendsto N U atTop) (f : ℕ → ℝ)
    (h : ∀ n, |f n| ≤ (N n : ℝ)^e) :
    Tendsto (fun n => f n / (b : ℝ)^(N n)) U (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_pow_const_div_const_pow_of_one_lt e hb').comp hN)
    (.of_forall fun _ => abs_nonneg _) (.of_forall fun i => ?_)
  simp only [Function.comp_apply, abs_div, abs_of_nonneg (show (0:ℝ) ≤ (b:ℝ)^N i by positivity)]
  exact div_le_div_of_nonneg_right (h i) (by positivity)

/-- No restriction on the competitor widths is needed. Even a window of
width n^e can contain only permutations of the selected word. -/
theorem isolated [Finite ι] (hb : 1 < b) (l : List (ι × ℤ))
    (hr : Rigid (weight S) (correction S) l) (e : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ v : List (ι × ℕ), v.length ≤ l.length →
      (v.Perm (realize S n l)) ∨ cost S v + n^e ≤ target S l n ∨
          target S l n + n^e ≤ cost S v := by
  by_contra h
  have bad (k : ℕ) : ∃ n ≥ k, ∃ v : List (ι × ℕ), v.length ≤ l.length ∧
      ¬v.Perm (realize S n l) ∧ |(cost S v : ℝ) - target S l n| ≤ (n:ℝ)^e := by
    by_contra hk
    apply h
    refine eventually_atTop.mpr ⟨k, fun n hn v hv => ?_⟩
    by_contra! hx
    refine hk ⟨n,hn,v,hv,hx.1,abs_le.mpr ?_⟩
    obtain ⟨h₁,h₂⟩ := hx.2
    have ht : (target S l n : ℝ) < cost S v + (n : ℝ)^e := by exact_mod_cast h₁
    have hu : (cost S v : ℝ) < target S l n + (n : ℝ)^e := by exact_mod_cast h₂
    constructor <;> linarith
  choose N hn v hv hbad hclose using bad
  let U := hyperfilter ℕ
  have hN : Tendsto N U atTop := (tendsto_atTop_mono hn tendsto_id).mono_left
    Nat.hyperfilter_le_atTop
  have hz := norm_close hb e U N hN (fun i => (cost S (v i) : ℝ) - target S l (N i)) hclose
  have hz' := hz.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN)
  have hprim : Tendsto (fun i => (cost S (v i) : ℝ) / radixScale b (N i)) U
      (𝓝 (l.map (weight S)).sum) := by
    have hp := hz'.add ((target_first S hb l).comp hN)
    rw [zero_add] at hp
    exact hp.congr' (.of_forall fun i => by
      simp only [Function.comp_apply, radixScale, div_div, mul_comm ((b:ℝ) ^ N i), sub_div,
        sub_add_cancel])
  obtain ⟨s,hs,hsu⟩ := collect_words S hb U N hN _ l.length v (.of_forall hv)
    ((hprim.eventually_lt_const (lt_add_one _)).mono (fun _ hlt => hlt.le))
  have he := tendsto_nhds_unique hs hprim
  have hle : s.length ≤ l.length := by
    obtain ⟨j,hj⟩ := hsu.exists
    simpa [realize] using hj.length_le.trans (hv j)
  have eq := hr.full s hle he
  have hfix : ∀ᶠ i in U, v i = realize S (N i) s := by
    filter_upwards [hsu] with i hi
    exact (hi.eq_of_length_le (by simpa [realize, eq] using hv i)).symm
  have hsecond := hz.add ((target_second S l).comp hN)
  rw [zero_add] at hsecond
  have hsec : (s.map (correction S)).sum = (l.map (correction S)).sum := by
    refine tendsto_nhds_unique ((target_second S s).comp hN) (hsecond.congr' ?_)
    filter_upwards [hfix] with i hi
    simp only [Function.comp_apply, hi, he, target, ← add_div]
    ring
  obtain ⟨i,hi⟩ := hfix.exists
  apply hbad i
  rw [hi]
  exact (hr.unique s hle he hsec).map _

/-- A quadratic cutoff includes the target and has a polynomial margin
against the tails of every stream. -/
theorem cutoff_margin (hb : 1 < b) (l : List (ι × ℤ)) (e : ℕ) (i : ι) :
    ∀ᶠ n : ℕ in atTop, target S l n + n^e ≤ (S i).len (n^2) := by
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  have hl := target_first S hb l
  have hsmall : Tendsto (fun n : ℕ => (n:ℝ)^e / radixScale b n) atTop (𝓝 0) := by
    simpa only [radixScale, div_div, mul_comm ((b:ℝ) ^ _)] using
      (tendsto_pow_const_div_const_pow_of_one_lt e hb').div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨k,hk⟩ := ((S i).large.eventually
    (eventually_gt_atTop ((l.map (weight S)).sum + 0))).exists
  filter_upwards [(hl.add hsmall).eventually_lt ((S i).first hb k) hk,
    width_range _ (S i).hd k, eventually_gt_atTop (0:ℕ)] with n hn hw hn'
  apply le_trans _ ((S i).mono hw.2)
  have hp : 0 < radixScale b n := by unfold radixScale; positivity
  rw [← add_div] at hn
  exact_mod_cast (le_of_lt ((div_lt_div_iff_of_pos_right hp).mp hn))

end PolySeam
end
