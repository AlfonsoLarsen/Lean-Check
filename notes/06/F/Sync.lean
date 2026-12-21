module

public import Mathlib

/-! Simultaneous returns of powers, by compactness of a finite cube.
A dyadic common scale suffices, even if several bases are powers of the same integer. -/

@[expose] public section

open Real Filter Topology

namespace Fred

private theorem index_growth {w : ℕ → ℕ} (hw : StrictMono w) (a b : ℕ) (hab : a ≤ b) :
    w a + b ≤ w b + a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    have : w b < w (b+1) := hw (Nat.lt_succ_self b)
    omega

/-- Simultaneous approximation, with exponents of a common dyadic scale. -/
theorem sync_two {ι : Type} [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 2 ≤ d i) :
    ∃ (m : ℕ → ℕ) (n : ι → ℕ → ℕ), StrictMono m ∧ (∀ i, Tendsto (n i) atTop atTop) ∧
    ∀ i, Tendsto (fun k => (d i : ℝ) ^ n i k / (2 : ℝ) ^ m k) atTop (𝓝 1) := by
  have h₁ (i : ι) : 1 < (d i : ℝ) := by exact_mod_cast hd i
  have hlog (i : ι) := Real.log_pos (h₁ i)
  let r := fun i => Real.log 2 / Real.log (d i)
  have hr (i : ι) : 0 < r i := div_pos (Real.log_pos (by norm_num)) (hlog i)
  let z := fun (i : ι) (k : ℕ) => ⌊(k : ℝ) * r i⌋₊
  let f := fun (k : ℕ) i => (k : ℝ) * r i - (z i k : ℝ)
  have hf (k : ℕ) : f k ∈ Set.Icc (0 : ι → ℝ) 1 := by
    constructor
    · exact fun i => sub_nonneg.mpr (Nat.floor_le (mul_nonneg k.cast_nonneg (hr i).le))
    · intro i
      change (k : ℝ) * r i - ↑⌊(k : ℝ) * r i⌋₊ ≤ 1
      linarith [Nat.lt_floor_add_one ((k : ℝ) * r i)]
  obtain ⟨a,_,w,hw,ha⟩ := isCompact_Icc.tendsto_subseq hf
  let b := fun k => w k + k + 1
  have hb (k : ℕ) : k ≤ b k := by unfold b; omega
  have hbw (k : ℕ) : w k ≤ w (b k) := hw.monotone (hb k)
  have hb' : Tendsto b atTop atTop := tendsto_atTop_mono hb tendsto_id
  let m := fun k => w (b k) - w k
  have hm : StrictMono m := by
    apply strictMono_nat_of_lt_succ
    intro k
    have hstep : b k ≤ b (k+1) := by
      have : w k < w (k+1) := hw (Nat.lt_succ_self k)
      unfold b; omega
    have h := index_growth hw _ _ hstep
    have := hbw k
    unfold m
    unfold b at *
    omega
  let n := fun i k => z i (w (b k)) - z i (w k)
  have hlim (i : ι) :
      Tendsto (fun k => (n i k : ℝ) - (m k : ℝ) * r i) atTop (𝓝 0) := by
    have hai := tendsto_pi_nhds.mp ha i
    have h := hai.sub (hai.comp hb')
    rw [sub_self] at h
    apply h.congr'
    refine Eventually.of_forall fun k => ?_
    have hz : z i (w k) ≤ z i (w (b k)) :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hbw k)) (hr i).le)
    change f (w k) i - f (w (b k)) i = _
    dsimp only [f, m, n]
    rw [Nat.cast_sub hz, Nat.cast_sub (hbw k)]
    ring
  refine ⟨m,n,hm,?_,?_⟩
  · intro i
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    have hmt : Tendsto (fun k => (m k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop
    apply ((hmt.atTop_mul_const (hr i)).atTop_add (hlim i)).congr'
    exact Eventually.of_forall fun k => by dsimp; ring
  · intro i
    have hx := (hlim i).mul_const (Real.log (d i))
    rw [zero_mul] at hx
    have h := (Real.continuous_exp.tendsto _).comp hx
    rw [Real.exp_zero] at h
    apply h.congr'
    refine Eventually.of_forall fun k => ?_
    simp only [Function.comp_apply, sub_mul, mul_assoc, r,
      div_mul_cancel₀ _ (hlog i).ne', Real.exp_sub, Real.exp_natCast_mul,
      Real.exp_log (zero_lt_one.trans (h₁ i)), Real.exp_log (by norm_num : (0:ℝ) < 2)]

theorem sync {ι : Type} [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 2 ≤ d i) :
    ∃ (u : ℕ → ℕ) (n : ι → ℕ → ℕ), StrictMono u ∧ (∀ k, 0 < u k) ∧
      (∀ i, Tendsto (n i) atTop atTop) ∧
      ∀ i, Tendsto (fun k => ((d i : ℝ) ^ n i k) / (u k : ℝ)) atTop (𝓝 1) := by
  obtain ⟨m,n,hm,hn,hl⟩ := sync_two d hd
  refine ⟨fun k => 2 ^ m k, n, ?_, fun k => pow_pos (by decide) _, hn, ?_⟩
  · exact (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).comp hm
  · intro i
    simpa using hl i

#print axioms sync_two
#print axioms sync

end Fred
