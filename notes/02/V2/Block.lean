module

public import V2.Trunc
public import V2.Tails
public import V2.Offsets

/-! # Truncación de un bloque de longitud fija en la ventana móvil -/

@[expose] public section

open Filter Topology Kepler.Fib Polynomial
namespace Kepler.Moving

/-- El signo alternante tiene cuadrado uno y por ello pertenece a
cualquier subanillo del cuerpo de gérmenes. -/
theorem sign_mem (A : Subring H) (v : ℕ → ℕ) :
    mk (fun k => (-1 : ℝ) ^ v k) ∈ A := by
  have sq : (mk (fun k => (-1 : ℝ) ^ v k)) ^ 2 = 1 := by
    rw [← map_pow, ← map_one mk]
    apply congrArg mk
    funext k
    change ((-1 : ℝ) ^ v k) ^ 2 = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]
  rcases sq_eq_one_iff.mp sq with h | h
  · rw [h]
    exact A.one_mem
  · rw [h]
    exact A.neg_mem A.one_mem

theorem row_eq (u : ℕ → ℕ) (hp : ∀ i, 0 < u i) (j : ℕ) :
    mk (fun k => term u (k + j)) =
      (mk fun k => t ^ u (k + j)) +
        (mk fun k => (-1 : ℝ) ^ u (k + j)) * (mk fun k => t ^ u (k + j)) ^ 2 *
          mk (fun k => term u (k + j)) := by
  rw [← map_pow, ← map_mul, ← map_mul, ← map_add]
  apply congrArg mk
  funext k
  let n := u (k + j)
  change term u (k + j) = t ^ n + (-1 : ℝ) ^ n * (t ^ n) ^ 2 * term u (k + j)
  have hden := lt_of_lt_of_le (sub_pos.mpr t_lt_one) (denom_ge n (hp _))
  have he : term u (k + j) * (1 - (-1 : ℝ) ^ n * t ^ (2 * n)) = t ^ n :=
    (eq_div_iff hden.ne').mp (binet_recip n (hp _))
  rw [mul_comm, sub_mul, one_mul] at he
  rw [← pow_mul, Nat.mul_comm n 2]
  exact sub_eq_iff_eq_add.mp he

/-- Hasta el último índice incluido, todos los exponentes principales
son múltiplos positivos de b. El resto total tiene orden mayor que el
exponente principal del primer término omitido. -/
theorem block {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    {a b : ℕ} (hab : b < a) (hb : 2 ≤ b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)))
    {E : Subfield ℝ} [NumberField E] (htE : t ∈ E) (L : ℕ)
    (hU : (mk fun k => t ^ (u k / b ^ (L + 1))) ∈ S u hu) :
    let U := mk fun k => t ^ (u k / b ^ (L + 1))
    let w := a ^ (L + 1)
    ∃ f : Polynomial H, (∀ i, f.coeff i ∈ R u hu E) ∧
      ∃ z ∈ S u hu, (mk fun k => ∑ j ∈ Finset.range (L + 1), term u (k + j)) -
        f.eval (U ^ b) = U ^ (w + 1) * z := by
  intro U w
  have hb0 : 0 < b := lt_of_lt_of_le (by decide : 0 < 2) hb
  have ha0 := hb0.trans hab
  have hrs := R_le_S u hu E
  have one (j : ℕ) (hj : j ≤ L) :
      ∃ f : Polynomial H, (∀ i, f.coeff i ∈ R u hu E) ∧
        ∃ z ∈ S u hu, (mk fun k => term u (k + j)) - f.eval (U ^ b) = U ^ (w + 1) * z := by
    obtain ⟨c, hc, _, hc'⟩ := offset_factor hu hp hb hlim htE (Nat.le_succ_of_le hj)
    let n := a ^ j * b ^ (L - j)
    have hn : 0 < n := Nat.mul_pos (pow_pos ha0 _) (pow_pos hb0 _)
    have hd : a ^ j * b ^ (L + 1 - j) = b * n := by
      rw [Nat.succ_sub hj, pow_succ', mul_left_comm]
    rw [hd] at hc'
    have hT : (mk fun k => term u (k + j)) ∈ S u hu := by
      obtain ⟨h, hh, he⟩ := term_scaled u hu hp j
      rw [he, hc']
      exact (S u hu).mul_mem ((S u hu).mul_mem ((S u hu).pow_mem hU _) (hrs hc)) hh
    have he := row_eq u hp j
    rw [hc'] at he
    exact one_trunc _ _ hrs hU hc (sign_mem _ (fun k => u (k + j))) hT hb0 hn he w
  have partial_sum (m : ℕ) (hm : m ≤ L + 1) :
      ∃ f : Polynomial H, (∀ i, f.coeff i ∈ R u hu E) ∧
        ∃ z ∈ S u hu, (mk fun k => ∑ j ∈ Finset.range m, term u (k + j)) -
          f.eval (U ^ b) = U ^ (w + 1) * z := by
    induction m with
    | zero =>
      refine ⟨0, fun i => ?_, 0, (S u hu).zero_mem, ?_⟩
      · rw [coeff_zero]
        exact (R u hu E).zero_mem
      · simp
        rfl
    | succ m ih =>
      obtain ⟨f, hf, z, hz, hfz⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨g, hg, y, hy, hgy⟩ := one m (Nat.le_of_succ_le_succ hm)
      refine ⟨f + g, fun i => ?_, z + y, (S u hu).add_mem hz hy, ?_⟩
      · rw [coeff_add]
        exact (R u hu E).add_mem (hf i) (hg i)
      · have hsum : (mk fun k => ∑ j ∈ Finset.range (m + 1), term u (k + j)) =
            (mk fun k => ∑ j ∈ Finset.range m, term u (k + j)) + (mk fun k => term u (k + m)) := by
          rw [← map_add]
          apply congrArg mk
          funext k
          exact Finset.sum_range_succ _ _
        rw [hsum, eval_add, add_sub_add_comm, hfz, hgy, mul_add]
  exact partial_sum (L + 1) le_rfl

end Kepler.Moving
