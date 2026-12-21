module

public import Seam.JumpsDef

/-! # Retornos de longitud acotada y defectos acotados -/

@[expose] public section

open Filter Topology
namespace Seam

/-- Un camino de intervalos anidados alcanza cualquier ventana de longitud L. -/
theorem jump_reach {N L : ℕ} {lo hi : ℕ → ℝ}
    (hs : ∀ k ≥ N, ∃ i : ℕ, 1 ≤ i ∧ i ≤ L ∧
      lo k ≤ lo (k + i) ∧ hi (k + i) ≤ hi k)
    {k : ℕ} (hk : N ≤ k) (n : ℕ) (hn : k ≤ n) :
    ∃ i : ℕ, i ≤ L ∧ lo k ≤ lo (n + i) ∧ hi (n + i) ≤ hi k := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, Nat.zero_le _, le_rfl, le_rfl⟩
  | succ n hkn ih =>
    obtain ⟨i, hil, hlo, hhi⟩ := ih
    cases i with
    | zero =>
      obtain ⟨j, hj, hjl, hlj, hhj⟩ := hs n (hk.trans hkn)
      refine ⟨j-1, by omega, ?_⟩
      rw [show n + 1 + (j-1) = n + j by omega]
      exact ⟨hlo.trans hlj, hhj.trans hhi⟩
    | succ i =>
      refine ⟨i, by omega, ?_⟩
      rw [show n + 1 + i = n + i.succ by omega]
      exact ⟨hlo, hhi⟩

/-- Si todo punto admite un salto hacia un intervalo menor y los centros
positivos tienen razón límite 1, cualesquiera dos intervalos se cortan. -/
theorem jump_intersect {N L : ℕ} {lo hi x : ℕ → ℝ}
    (hs : ∀ k ≥ N, ∃ i : ℕ, 1 ≤ i ∧ i ≤ L ∧
      lo k ≤ lo (k+i) ∧ hi (k+i) ≤ hi k)
    (hx : ∀ k, 0 < x k) (hlx : ∀ k, lo k ≤ x k) (hxh : ∀ k, x k ≤ hi k)
    (hlim : ∀ i, Tendsto (fun n => x (n+i) / x n) atTop (𝓝 1))
    {k l : ℕ} (hk : N ≤ k) (hl : N ≤ l) : lo k ≤ hi l := by
  by_contra! hlt
  have hh : ∀ᶠ n in atTop, ∀ i ∈ Set.Iic L, ∀ j ∈ Set.Iic L,
      x (n+i) / x (n+j) * hi l < lo k := by
    apply (eventually_all_finite (Set.finite_Iic L)).mpr
    intro i _
    apply (eventually_all_finite (Set.finite_Iic L)).mpr
    intro j _
    have hv := ((hlim i).div (hlim j) one_ne_zero).mul_const (hi l)
    rw [div_one, one_mul] at hv
    filter_upwards [hv.eventually (gt_mem_nhds hlt)] with n hn
    simpa only [Pi.div_apply, div_div_div_cancel_right₀ (hx n).ne'] using hn
  obtain ⟨n, h, hnk, hnl⟩ :=
    (hh.and ((eventually_ge_atTop k).and (eventually_ge_atTop l))).exists
  obtain ⟨i, hi', hil, -⟩ := jump_reach hs hk n hnk
  obtain ⟨j, hj', -, hjh⟩ := jump_reach hs hl n hnl
  have hxj := (hxh _).trans hjh
  have hle := mul_le_mul_of_nonneg_left hxj (div_pos (hx (n+i)) (hx (n+j))).le
  rw [div_mul_cancel₀ _ (hx _).ne'] at hle
  exact (not_lt_of_ge ((hil.trans (hlx _)).trans hle)) (h i hi' j hj')

theorem jump_step_bound {L : ℕ} {u : ℕ → ℕ} (hu : ∀ k, 0 < u k)
    {r : ℝ} (hr : 1 < r)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 r))
    (hjump : ∃ C : ℝ, ∀ᶠ k in atTop, ∃ i, 1 ≤ i ∧ i ≤ L ∧
      |(u (k+i):ℝ) - r^i * (u k:ℝ)| ≤ C) :
    ∃ M : ℝ, ∀ᶠ k in atTop, |(u (k+1):ℝ) - r * (u k:ℝ)| ≤ M := by
  obtain ⟨C,hC⟩ := hjump
  obtain ⟨N,hN⟩ := eventually_atTop.1 hC
  have hp : 0 < r := zero_lt_one.trans hr
  have hC0 : 0 ≤ C := by
    obtain ⟨i,_,_,hi⟩ := hN N le_rfl
    exact (abs_nonneg _).trans hi
  let B := C/(r-1)
  have hB : 0 ≤ B := div_nonneg hC0 (sub_nonneg.mpr hr.le)
  let lo (k : ℕ) := ((u k : ℝ) - B) / r^k
  let hi (k : ℕ) := ((u k : ℝ) + B) / r^k
  let x (k : ℕ) := (u k : ℝ) / r^k
  have hs : ∀ k ≥ N, ∃ i : ℕ, 1 ≤ i ∧ i ≤ L ∧
      lo k ≤ lo (k+i) ∧ hi (k+i) ≤ hi k := by
    intro k hk
    obtain ⟨i, hi1, hil, hij⟩ := hN k hk
    have hc : C ≤ (r^i - 1)*B := by
      have hri : r ≤ r^i := by simpa using pow_le_pow_right₀ hr.le hi1
      calc
        C = (r-1)*B := (mul_div_cancel₀ _ (sub_pos.mpr hr).ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_right hri 1) hB
    obtain ⟨hl,hh⟩ := abs_le.mp hij
    refine ⟨i,hi1,hil,?_⟩
    unfold lo hi
    rw [pow_add, div_le_div_iff₀ (pow_pos hp _) (mul_pos (pow_pos hp _) (pow_pos hp _)),
      div_le_div_iff₀ (mul_pos (pow_pos hp _) (pow_pos hp _)) (pow_pos hp _)]
    constructor
    · rw [mul_left_comm, ← mul_comm (r^k), mul_le_mul_iff_right₀ (pow_pos hp k)]
      linarith
    · rw [mul_left_comm ((u k : ℝ) + B), ← mul_comm (r^k),
        mul_le_mul_iff_right₀ (pow_pos hp k)]
      linarith
  have hx (k : ℕ) : 0 < x k := div_pos (Nat.cast_pos.mpr (hu k)) (pow_pos hp k)
  have hlx (k : ℕ) : lo k ≤ x k :=
    div_le_div_of_nonneg_right (sub_le_self _ hB) (pow_pos hp _).le
  have hxh (k : ℕ) : x k ≤ hi k :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right hB) (pow_pos hp _).le
  have hrat (i : ℕ) : Tendsto (fun n => x (n+i) / x n) atTop (𝓝 1) := by
    have ht := (Kepler.Moving.ratio_steps hu hlim i).div_const (r^i)
    rw [div_self (pow_pos hp i).ne'] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [x]
    rw [pow_add]
    have hnp : 0 < (u n : ℝ) := Nat.cast_pos.mpr (hu n)
    field_simp
  refine ⟨(r+1)*B, ?_⟩
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk' : N ≤ k+1 := by omega
  have h1 := jump_intersect hs hx hlx hxh hrat hk hk'
  have h2 := jump_intersect hs hx hlx hxh hrat hk' hk
  unfold lo hi at h1 h2
  rw [pow_succ, div_le_div_iff₀ (pow_pos hp _) (mul_pos (pow_pos hp _) hp),
    mul_left_comm, ← mul_comm (r^k), mul_le_mul_iff_right₀ (pow_pos hp k)] at h1
  rw [pow_succ, div_le_div_iff₀ (mul_pos (pow_pos hp _) hp) (pow_pos hp _),
    mul_left_comm ((u k : ℝ)+B), ← mul_comm (r^k), mul_le_mul_iff_right₀ (pow_pos hp k)] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Seam
