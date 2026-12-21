module

public import Kepler.Leading
public import Mathlib.Topology.Algebra.Order.Group

/-! # Separación de órdenes en la evaluación del auxiliar -/

@[expose] public section

namespace Kepler.Fib

open Filter Topology

theorem lower_limit {u f : ℕ → ℝ} {m k : ℕ} {c : ℝ}
    (hp : ∀ n, 0 < u n) (hu : Tendsto u atTop (𝓝 0)) (hk : k < m)
    (hf : Tendsto (fun n ↦ f n / u n ^ m) atTop (𝓝 c)) :
    Tendsto (fun n ↦ f n / u n ^ k) atTop (𝓝 0) := by
  have ht := hf.mul (hu.pow (m - k))
  rw [zero_pow (Nat.sub_pos_of_lt hk).ne', mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
  change f n / u n ^ m * u n ^ (m - k) = f n / u n ^ k
  rw [eq_div_iff (pow_ne_zero _ (hp n).ne'), mul_assoc, ← pow_add, Nat.sub_add_cancel hk.le,
    div_mul_cancel₀ _ (pow_ne_zero _ (hp n).ne')]

theorem leads_add_higher {u f g : ℕ → ℝ} {m k : ℕ} {c : ℝ}
    (hp : ∀ n, 0 < u n) (hu : Tendsto u atTop (𝓝 0)) (hk : k < m)
    (hf : Leads u f k) (hg : Tendsto (fun n ↦ g n / u n ^ m) atTop (𝓝 c)) :
    Leads u (fun n ↦ f n + g n) k := by
  obtain ⟨d, hd, ht⟩ := hf
  refine ⟨d, hd, ?_⟩
  simpa only [add_div, add_zero] using ht.add (lower_limit hp hu hk hg)

theorem leads_small {u f : ℕ → ℝ} {N k : ℕ}
    (hp : ∀ n, 0 < u n) (hu : Tendsto u atTop (𝓝 0)) (hk : N < k)
    (hf : Leads u f k) : ∀ᶠ n in atTop, f n ≠ 0 ∧ |f n| ≤ u n ^ N := by
  obtain ⟨d, hd, ht⟩ := hf
  have hsmall := (lower_limit hp hu hk ht).abs
  rw [abs_zero] at hsmall
  filter_upwards [ht.eventually_ne hd, hsmall.eventually (gt_mem_nhds zero_lt_one)]
    with n hn hlt
  change |f n / u n ^ N| < 1 at hlt
  rw [abs_div, abs_of_pos (pow_pos (hp n) N), div_lt_iff₀ (pow_pos (hp n) N), one_mul] at hlt
  refine ⟨?_, hlt.le⟩
  intro he
  apply hn
  simp only [he, zero_div]

/-- La parte lineal en δ tiene orden impar, la parte sin δ tiene orden
par si no se anula, y el resto cuadrático tiene orden estrictamente
superior al de la parte lineal. -/
theorem order_separation {u F G δ R : ℕ → ℝ} {w N j : ℕ}
    (hp : ∀ n, 0 < u n) (hu : Tendsto u atTop (𝓝 0))
    (hN : 0 < N) (hw : 2 * N < w) (ho : Odd w) (hj : j < N)
    (hF : (∀ n, F n = 0) ∨ ∃ m : ℕ, N ≤ m ∧ Leads u F (2 * m))
    (hG : Leads u G (2 * j)) (hδ : Leads u δ w)
    (hR : ∃ r : ℝ, Tendsto R atTop (𝓝 r)) :
    ∀ᶠ n in atTop, (F n + δ n * G n + (δ n) ^ 2 * R n ≠ 0 ∧
      |F n + δ n * G n + (δ n) ^ 2 * R n| ≤ u n ^ N) := by
  obtain ⟨a, ha, hδa⟩ := hδ
  obtain ⟨b, hb, hGb⟩ := hG
  obtain ⟨r, hRr⟩ := hR
  have hlin : Leads u (fun n ↦ δ n * G n) (w + 2 * j) := by
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    simpa only [div_mul_div_comm, pow_add] using hδa.mul hGb
  have hquad : Tendsto (fun n ↦ δ n ^ 2 * R n / u n ^ (w + w)) atTop
      (𝓝 (a * a * r)) := by
    refine ((hδa.mul hδa).mul hRr).congr' (Eventually.of_forall fun n ↦ ?_)
    change δ n / u n ^ w * (δ n / u n ^ w) * R n = δ n ^ 2 * R n / u n ^ (w + w)
    rw [div_mul_div_comm, div_mul_eq_mul_div, pow_add, pow_two]
  let H (n : ℕ) := δ n * G n + δ n ^ 2 * R n
  have hH : Leads u H (w + 2 * j) := leads_add_higher hp hu (by omega) hlin hquad
  have hgt : N < w + 2 * j := by omega
  simp only [add_assoc]
  rcases hF with hzero | ⟨m, hm, hFm⟩
  · simp only [hzero, zero_add]
    exact leads_small hp hu hgt hH
  · obtain ⟨l, hl⟩ := ho
    have hne : 2 * m ≠ w + 2 * j := by omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨_, _, hHt⟩ := hH
      exact leads_small hp hu (show N < 2 * m by omega) (leads_add_higher hp hu hlt hFm hHt)
    · obtain ⟨_, _, hFt⟩ := hFm
      have hsum := leads_small hp hu hgt (leads_add_higher hp hu hlt hH hFt)
      simpa only [H, add_comm (F _)] using hsum

end Kepler.Fib
