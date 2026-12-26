module

public import PolySeam.Words

@[expose] public section

/-! # A common denominator for bounded words of stream coefficients -/

namespace PolySeam
open Filter

variable {ι : Type} {b : ℕ}

private theorem enlarge_den {x : ℝ} {d D : ℕ} (hd : d ∣ D)
    (hx : ∃ z : ℤ, x * d = (z : ℝ)) : ∃ z : ℤ, x * D = (z : ℝ) := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨a, ha⟩ := hx
  exact ⟨a * k, by rw [Nat.cast_mul, ← mul_assoc, ha, Int.cast_mul, Int.cast_natCast]⟩

private theorem amplitude_den (S : ι → Stream b) {D M : ℕ}
    (hclear : ∀ i, ∀ h ≤ M, ∃ z : ℤ, (S i).u h * D = (z : ℝ))
    (v : List (ι × ℕ)) (hv : ∀ x ∈ v, x.2 ≤ M) :
    ∃ z : ℤ, amplitude S v * (↑(D ^ v.length) : ℝ) = (z : ℝ) := by
  induction v with
  | nil => exact ⟨1, by simp [amplitude]⟩
  | cons x v ih =>
    obtain ⟨a, ha⟩ := hclear x.1 x.2 (hv x (List.mem_cons_self ..))
    obtain ⟨z, hz⟩ := ih (fun y hy => hv y (List.mem_cons_of_mem _ hy))
    refine ⟨a * z, ?_⟩
    rw [amp_cons, List.length_cons, pow_succ, Nat.cast_mul, Int.cast_mul, ← ha, ← hz]
    ring

/-- The cost of the common denominator is at most `n^5` radix digits
eventually. In fact the proof gives `q * (∑ i, c i) * (n^2+1)^2`. -/
theorem word_den [Fintype ι] (S : ι → Stream b) (hb : 1 < b) (q : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ D : ℕ, 0 < D ∧ D ≤ b ^ (n ^ 5) ∧
      ∀ v : List (ι × ℕ), v.length ≤ q → (∀ x ∈ v, x.2 ≤ n ^ 2) →
      ∃ z : ℤ, amplitude S v * D = (z : ℝ) := by
  choose c hc using fun i => (S i).den
  let C := ∑ i, c i
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (4 * C * q)] with n hn hn'
  choose D hD hle hclear using fun i => hc i (n ^ 2)
  let E := ∏ i, D i
  have hE : 0 < E := Finset.prod_pos (fun i _ => hD i)
  have hE' : E ≤ b ^ (C * (n ^ 2 + 1) ^ 2) := by
    unfold C E
    rw [Finset.sum_mul, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun i _ => hle i)
  refine ⟨E ^ q, pow_pos hE q, ?_, ?_⟩
  · apply (Nat.pow_le_pow_left hE' q).trans
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by omega : 0 < b)
    have h2 : n ^ 2 + 1 ≤ 2 * n ^ 2 := by
      have := Nat.one_le_pow 2 n hn
      omega
    calc
      C * (n ^ 2 + 1) ^ 2 * q ≤ C * (2 * n ^ 2) ^ 2 * q :=
        Nat.mul_le_mul_right q (Nat.mul_le_mul_left C (Nat.pow_le_pow_left h2 2))
      _ = 4 * C * q * n ^ 4 := by ring
      _ ≤ n * n ^ 4 := Nat.mul_le_mul_right _ hn'
      _ = n ^ 5 := by ring
  · intro v hv hM
    apply enlarge_den (Nat.pow_dvd_pow E hv)
    refine amplitude_den S ?_ v hM
    exact fun i h hh => enlarge_den (Finset.dvd_prod_of_mem D (Finset.mem_univ i))
      (hclear i h hh)

end PolySeam
