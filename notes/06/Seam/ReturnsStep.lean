module

public import Seam.JumpsDef
public import Seam.ReturnsUniform

/-! # La relación lineal determina el próximo defecto de la sucesión -/

@[expose] public section
open Filter Topology

namespace Seam

private theorem coef_ratio {a b : ℕ} (hb : 2 ≤ b) (m : ℕ → ℕ)
    {i : ℕ} (heq : m i * a ^ i = m 0 * b ^ i) :
    (m i : ℝ) * ((a : ℝ) / b) ^ i = (m 0 : ℝ) := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero i hb')]
  exact_mod_cast heq

/-- El retorno del término de índice cero produce un salto de longitud acotada. -/
theorem relation_jumps {a b : ℕ} (hb : 2 ≤ b) {u : ℕ → ℕ}
    {α : ℂ} (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (I : Finset ℕ) (m : ℕ → ℕ) (c : ℕ → ℂ) (h0 : 0 ∈ I)
    (hpos : ∀ i ∈ I, 0 < m i) (hc0 : ∀ i ∈ I, c i ≠ 0)
    (heq : ∀ i ∈ I, m i * a ^ i = m 0 * b ^ i)
    (hs : ∀ᶠ k in atTop, ∑ i ∈ I, c i * α ^ (m i * u (k+i)) = 0)
    {L : ℕ} (hm : ∀ i ∈ I, i ≤ L) :
    ∃ C : ℝ, ∀ᶠ k in atTop, ∃ i, 1 ≤ i ∧ i ≤ L ∧
      |(u (k+i) : ℝ) - ((a : ℝ)/b)^i * (u k : ℝ)| ≤ C := by
  obtain ⟨C, hC⟩ := uniform_return ha0 ha1 I c h0 (hc0 _ h0)
  refine ⟨C, ?_⟩
  filter_upwards [hs] with k hk
  obtain ⟨i, hi, hi0, h₁, h₂⟩ := hC (fun j => m j * u (k+j)) hk
  refine ⟨i, by omega, hm _ hi, ?_⟩
  simp only [Nat.add_zero] at h₁ h₂
  have h₁' : (m i : ℝ) * u (k+i) ≤ (m 0 : ℝ) * u k + C := by exact_mod_cast h₁
  have h₂' : (m 0 : ℝ) * u k ≤ (m i : ℝ) * u (k+i) + C := by exact_mod_cast h₂
  apply (le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.mpr (hpos i hi))).trans
  rw [← abs_of_nonneg (Nat.cast_nonneg (m i) : 0 ≤ (m i : ℝ)), ← abs_mul,
    mul_sub, ← mul_assoc, coef_ratio hb m (heq _ hi)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem defect_compare {a b : ℕ} (hb : 2 ≤ b) (u : ℕ → ℕ) (k l j : ℕ) :
    defect a b u (k+j) = defect a b u (l+j) ↔
      (u (k+(j+1)) : ℝ) - u (l+(j+1)) =
      ((a : ℝ) / b) * ((u (k+j) : ℝ) - u (l+j)) := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_div_right_comm, eq_div_iff hb']
  unfold defect
  rw [← Int.cast_inj (α := ℝ)]
  push_cast
  rw [← Nat.add_assoc, ← Nat.add_assoc l]
  constructor <;> intro h <;> linarith

/-- Dos bloques con los mismos defectos iniciales dan el mismo último defecto.
La última potencia se recupera por su módulo, de modo que se permiten bases complejas. -/
theorem relation_determinism {a b : ℕ} (hb : 2 ≤ b) {u : ℕ → ℕ}
    {α : ℂ} (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (I : Finset ℕ) (m : ℕ → ℕ) (c : ℕ → ℂ)
    (hpos : ∀ i ∈ I, 0 < m i) (hc0 : ∀ i ∈ I, c i ≠ 0)
    (heq : ∀ i ∈ I, m i * a ^ i = m 0 * b ^ i)
    (hs : ∀ᶠ k in atTop, ∑ i ∈ I, c i * α ^ (m i * u (k+i)) = 0)
    {L : ℕ} (hL : 1 ≤ L) (hin : L ∈ I) (hm : ∀ i ∈ I, i ≤ L) :
    ∃ N : ℕ, ∀ k l, N ≤ k → N ≤ l →
      (∀ j, j+1 < L → defect a b u (k+j) = defect a b u (l+j)) →
      defect a b u (k+(L-1)) = defect a b u (l+(L-1)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs
  refine ⟨N, ?_⟩
  intro k l hk hl hd
  let r : ℝ := (a : ℝ)/b
  let Δ (i : ℕ) := (u (k+i) : ℝ) - u (l+i)
  have hrec (i : ℕ) (hi : i < L) : Δ i = r^i * Δ 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have eqstep : Δ (i+1) = r * Δ i := (defect_compare hb u k l i).mp (hd i hi)
      rw [eqstep, ih (by omega), pow_succ', mul_assoc]
  have scaled (i : ℕ) (hi : i ∈ I) :
      Δ i = r^i * Δ 0 ↔
      m i * u (k+i) + m 0 * u l = m i * u (l+i) + m 0 * u k := by
    have hm0 : (m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos i hi).ne'
    rw [← mul_right_inj' hm0, ← mul_assoc, show (m i : ℝ)*r^i = m 0 from coef_ratio hb m (heq _ hi)]
    dsimp only [Δ, Nat.add_zero]
    rw [mul_sub, mul_sub, sub_eq_sub_iff_add_eq_add, add_comm ((m 0 : ℝ) * u k)]
    norm_cast
  let T (x y i : ℕ) := c i * α ^ (m i * u (x+i) + m 0 * u y)
  have hT (x y : ℕ) (hx : N ≤ x) : ∑ i ∈ I, T x y i = 0 := by
    simp only [T, pow_add, ← mul_assoc, ← Finset.sum_mul, hN x hx, zero_mul]
  have hprev : ∑ i ∈ I.erase L, T k l i = ∑ i ∈ I.erase L, T l k i := by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hiL, hiI⟩ := Finset.mem_erase.mp hi
    have hil := lt_of_le_of_ne (hm i hiI) hiL
    dsimp only [T]
    rw [(scaled i hiI).mp (hrec i hil)]
  have hlast : T k l L = T l k L := by
    have hkl := hT k l hk
    have hlk := hT l k hl
    rw [← I.sum_erase_add _ hin, hprev] at hkl
    rw [← I.sum_erase_add _ hin] at hlk
    exact add_left_cancel (hkl.trans hlk.symm)
  have he := congrArg norm (mul_left_cancel₀ (hc0 _ hin) hlast)
  rw [norm_pow, norm_pow] at he
  have hrecL := (scaled L hin).mpr (pow_right_injective₀
    (norm_pos_iff.mpr ha0) ha1.ne he)
  apply (defect_compare hb u k l (L-1)).mpr
  change Δ (L-1+1) = r * Δ (L-1)
  rw [Nat.sub_add_cancel hL, hrecL, hrec (L-1) (by omega), ← mul_assoc,
    ← pow_succ', Nat.sub_add_cancel hL]

end Seam
