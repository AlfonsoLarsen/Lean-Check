module

public import Mathlib

/-! Simultaneous returns of powers, by compactness of a finite cube.
A dyadic common scale suffices, even if several bases are powers of the same integer. -/

@[expose] public section

open Real Filter Topology

namespace Fred

private theorem spaced_windows (L U : ℕ → ℕ) (hw : Tendsto (fun k => U k - L k) atTop atTop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i j, i < j → L (ψ j) + 2 * U (ψ i) < U (ψ j) := by
  have step (a : ℕ) : ∃ b : ℕ, a < b ∧ L b + 2 * U a < U b := by
    obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop a).and (hw.eventually (eventually_gt_atTop (2 * U a)))).exists
    exact ⟨b,hb,by omega⟩
  choose f hf hg using step
  let ψ : ℕ → ℕ := Nat.rec 0 (fun _ => f)
  have hψ (k) : ψ (k+1) = f (ψ k) := rfl
  have hstep (k : ℕ) : L (ψ (k+1)) + 2 * U (ψ k) < U (ψ (k+1)) := by
    rw [hψ]; exact hg _
  have hm : StrictMono (U ∘ ψ) := by
    apply strictMono_nat_of_lt_succ
    intro k
    simp only [Function.comp_apply]
    have := hstep k
    omega
  refine ⟨ψ, strictMono_nat_of_lt_succ (fun k => hf (ψ k)), ?_⟩
  rintro i (_|j) hij
  · omega
  have hji : U (ψ i) ≤ U (ψ j) := hm.monotone (Nat.le_of_lt_succ hij)
  have h := hstep j
  omega

/-- The common index can be prescribed within a subsequence of any sequence
of intervals whose widths tend to infinity on the binary logarithmic scale. -/
theorem sync_intervals {ι : Type} [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 2 ≤ d i)
    (L U : ℕ → ℕ) (hLU : Tendsto (fun k => U k - L k) atTop atTop) :
    ∃ (φ m : ℕ → ℕ) (n : ι → ℕ → ℕ), StrictMono φ ∧ StrictMono m ∧
    (∀ k, L (φ k) ≤ m k ∧ m k ≤ U (φ k)) ∧ (∀ i, Tendsto (n i) atTop atTop) ∧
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
  obtain ⟨ψ,hψ,hstep⟩ := spaced_windows L U hLU
  obtain ⟨a,_,v,hv,ha⟩ := isCompact_Icc.tendsto_subseq (fun k => hf (U (ψ k)))
  let φ := fun k => ψ (v (k+1))
  let w := fun k => U (ψ (v k))
  have he (k : ℕ) : L (φ k) + 2 * w k < w (k+1) := hstep _ _ (hv (Nat.lt_succ_self k))
  have hbw (k : ℕ) : w k ≤ w (k+1) := by have := he k; omega
  let m := fun k => w (k+1) - w k
  have hm : StrictMono m := by
    apply strictMono_nat_of_lt_succ
    intro k
    have := he (k+1)
    unfold m
    omega
  have hφ : StrictMono φ := fun _ _ h => hψ (hv (Nat.add_lt_add_right h 1))
  have hbounds (k : ℕ) : L (φ k) ≤ m k ∧ m k ≤ U (φ k) := by
    change L (φ k) ≤ w (k+1) - w k ∧ w (k+1) - w k ≤ w (k+1)
    have := he k
    omega
  let n := fun i k => z i (w (k+1)) - z i (w k)
  have hlim (i : ι) :
      Tendsto (fun k => (n i k : ℝ) - (m k : ℝ) * r i) atTop (𝓝 0) := by
    have hai := tendsto_pi_nhds.mp ha i
    have h := hai.sub (hai.comp (tendsto_add_atTop_nat 1))
    rw [sub_self] at h
    apply h.congr'
    refine Eventually.of_forall fun k => ?_
    have hz : z i (w k) ≤ z i (w (k+1)) :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hbw k)) (hr i).le)
    change f (w k) i - f (w (k+1)) i = _
    dsimp only [f, m, n]
    rw [Nat.cast_sub hz, Nat.cast_sub (hbw k)]
    ring
  refine ⟨φ,m,n,hφ,hm,hbounds,?_,?_⟩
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

/-- Every real quantity at least one lies between two consecutive powers of two. -/
private theorem enclose (x : ℝ) (hx : 1 ≤ x) :
    ∃ a : ℕ, x ≤ (2 : ℝ)^a ∧ (2 : ℝ)^a ≤ x * 2 := by
  classical
  have h : ∃ a : ℕ, x < (2 : ℝ)^a := pow_unbounded_of_one_lt x (by norm_num)
  refine ⟨Nat.find h, (Nat.find_spec h).le, ?_⟩
  match he : Nat.find h with
  | 0 => rw [pow_zero]; linarith
  | k+1 =>
    have hk : k < Nat.find h := by omega
    have hm : (2 : ℝ)^k ≤ x := le_of_not_gt (Nat.find_min h hk)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right hm (by norm_num)

/-- Within intervals of growing relative width, choose a subsequence and
common scales satisfying all the power approximations. -/
theorem sync_window {ι : Type} [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 2 ≤ d i)
    (A : ℕ → ℝ) (hA : ∀ i, 1 ≤ A i) :
    ∃ (u : ℕ → ℕ) (n : ι → ℕ → ℕ) (v : ℕ → ℕ),
      StrictMono u ∧ (∀ k, 0 < u k) ∧ (∀ i, Tendsto (n i) atTop atTop) ∧
      (∀ i, Tendsto (fun k => ((d i : ℝ) ^ n i k) / (u k : ℝ)) atTop (𝓝 1)) ∧
      StrictMono v ∧ (∀ k, A (v k) * (k+1 : ℝ) ≤ u k) ∧
      ∀ k, (u k : ℝ) ≤ A (v k) * (v k + 1 : ℝ) := by
  let w : ℕ → ℕ := fun k => 2 ^ (2 * k + 1)
  have hw : StrictMono w :=
    (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).comp
      (show StrictMono (fun k : ℕ => 2 * k + 1) from fun _ _ h => by dsimp; omega)
  choose a hlo hhi using fun k => enclose (A (w k)) (hA (w k))
  let L := fun k => a k + k
  let U := fun k => L k + k
  have hwidth : Tendsto (fun k => U k - L k) atTop atTop := by
    simp only [U, Nat.add_sub_cancel_left]
    exact tendsto_id
  obtain ⟨φ,m,n,hφ,hm,hbounds,hn,hr⟩ := sync_intervals d hd L U hwidth
  have hmono : StrictMono (fun k => (2 : ℕ)^m k) :=
    (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).comp hm
  refine ⟨fun k => 2 ^ m k, n, w ∘ φ, hmono, fun k => pow_pos (by decide) _,
    hn, fun i => by simpa using hr i, hw.comp hφ,?_,?_⟩
  · intro k
    have hk : k + 1 ≤ (2 : ℕ) ^ φ k := (show k + 1 ≤ (2:ℕ)^k from Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_right (by decide) (hφ.id_le k))
    have hkr : (k : ℝ) + 1 ≤ (2 : ℝ)^φ k := by exact_mod_cast hk
    simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ (2 : ℝ)^a (φ k) * (2 : ℝ)^φ k :=
        mul_le_mul (hlo _) hkr (by positivity) (by positivity)
      _ = (2 : ℝ)^L (φ k) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (hbounds k).1
  · intro k
    have hx : 0 ≤ A (w (φ k)) := zero_le_one.trans (hA _)
    simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ (2 : ℝ)^U (φ k) := pow_le_pow_right₀ (by norm_num) (hbounds k).2
      _ = (2 : ℝ)^a (φ k) * (2 : ℝ)^(2 * φ k) := by
        rw [← pow_add]
        congr 1; unfold U L; omega
      _ ≤ (A (w (φ k)) * 2) * (2 : ℝ)^(2 * φ k) :=
        mul_le_mul_of_nonneg_right (hhi _) (by positivity)
      _ = A (w (φ k)) * (w (φ k) : ℝ) := by
        rw [show (w (φ k) : ℝ) = (2 : ℝ)^(2 * φ k + 1) by simp [w], pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hx

#print axioms sync_intervals
#print axioms sync_window
end Fred
