module

public import Lambert.Offsets
public import Lambert.Tails
public import Lambert.Trunc

/-! Truncación simultánea en potencias del parámetro elevado a b. -/

@[expose] public section

open Filter Topology Kepler.Moving Polynomial
namespace Kepler.Lambert

/-- Hasta el último índice incluido, todos los exponentes principales
son múltiplos positivos de b. El resto total tiene orden mayor que el
exponente principal del primer término omitido. -/
theorem block {B : ℕ} (hB : 2 ≤ B) {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    {a b : ℕ} (hab : b < a) (hb : 2 ≤ b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)))
    (E : Subfield ℝ) [NumberField E] (L : ℕ)
    (hU : (mk fun k => t B ^ (u k / b ^ (L + 1))) ∈ S u hu) :
    let U := mk fun k => t B ^ (u k / b ^ (L + 1))
    let w := a ^ (L + 1)
    ∃ f : Polynomial H, (∀ i, f.coeff i ∈ Fr u hu E) ∧
      ∃ z ∈ S u hu, (mk fun k => ∑ j ∈ Finset.range (L + 1), term B u (k + j)) -
        f.eval (U ^ b) = U ^ (w + 1) * z := by
  intro U w
  have hb0 : 0 < b := lt_of_lt_of_le (by decide : 0 < 2) hb
  have ha0 := hb0.trans hab
  have hrs := Fr_le_S u hu E
  have one (j : ℕ) (hj : j ≤ L) :
      ∃ f : Polynomial H, (∀ i, f.coeff i ∈ Fr u hu E) ∧
        ∃ z ∈ S u hu, (mk fun k => term B u (k + j)) - f.eval (U ^ b) = U ^ (w + 1) * z := by
    obtain ⟨c, hc, _, hc'⟩ := offset_factor hB hu hp hb hlim E (Nat.le_succ_of_le hj)
    let n := a ^ j * b ^ (L - j)
    have hn : 0 < n := Nat.mul_pos (pow_pos ha0 _) (pow_pos hb0 _)
    have hd : a ^ j * b ^ (L + 1 - j) = b * n := by
      rw [Nat.succ_sub hj, pow_succ', mul_left_comm]
    rw [hd] at hc'
    have hT : (mk fun k => term B u (k + j)) ∈ S u hu := by
      obtain ⟨h, hh, he⟩ := term_scaled hB u hu hp j
      rw [he, hc']
      exact (S u hu).mul_mem ((S u hu).mul_mem ((S u hu).pow_mem hU _) (hrs hc)) hh
    have he := row_eq hB u hp j
    rw [hc'] at he
    exact trunc_lambert _ _ hrs hU hc hT hb0 hn he w
  have partial_sum (m : ℕ) (hm : m ≤ L + 1) :
      ∃ f : Polynomial H, (∀ i, f.coeff i ∈ Fr u hu E) ∧
        ∃ z ∈ S u hu, (mk fun k => ∑ j ∈ Finset.range m, term B u (k + j)) -
          f.eval (U ^ b) = U ^ (w + 1) * z := by
    induction m with
    | zero =>
      refine ⟨0, fun i => ?_, 0, (S u hu).zero_mem, ?_⟩
      · rw [coeff_zero]
        exact (Fr u hu E).zero_mem
      · simp
        rfl
    | succ m ih =>
      obtain ⟨f, hf, z, hz, hfz⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨g, hg, y, hy, hgy⟩ := one m (Nat.le_of_succ_le_succ hm)
      refine ⟨f + g, fun i => ?_, z + y, (S u hu).add_mem hz hy, ?_⟩
      · rw [coeff_add]
        exact (Fr u hu E).add_mem (hf i) (hg i)
      · have hsum : (mk fun k => ∑ j ∈ Finset.range (m + 1), term B u (k + j)) =
            (mk fun k => ∑ j ∈ Finset.range m, term B u (k + j)) +
              (mk fun k => term B u (k + m)) := by
          rw [← map_add]
          apply congrArg mk
          funext k
          exact Finset.sum_range_succ _ _
        rw [hsum, eval_add, add_sub_add_comm, hfz, hgy, mul_add]
  exact partial_sum (L + 1) le_rfl

end Kepler.Lambert
