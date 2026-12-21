module

public import Lambert.Block
public import Lambert.Scale

/-! Separación de las dos primeras clases y limpieza de todos los coeficientes. -/

@[expose] public section

open Filter Topology Kepler.Moving
namespace Kepler.Lambert

theorem auxiliary_raw {B : ℕ} (hB : 2 ≤ B) {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    {a b : ℕ} (hab : b < a) (hb : 2 ≤ b) (hcop : a.Coprime b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)))
    (E : Subfield ℝ) [NumberField E]
    {D L : ℕ} (hD : 0 < D) (hgap : b * (D ^ 2 * (4 * b ^ L)) < a ^ (L + 1)) :
    let U := mk fun k => t B ^ (u k / b ^ (L + 1))
    ∃ P : Fin (D * (4 * b ^ L)) → Fin (D + 1) → H, (∀ i j, P i j ∈ Fr u hu E) ∧
      let z := Kepler.Fib.evalAux P (U ^ b) (mk (tail B u))
      z ≠ 0 ∧ ∃ v ∈ S u hu, z = U ^ (b * (D ^ 2 * (4 * b ^ L))) * v := by
  let U := mk fun k => t B ^ (u k / b ^ (L + 1))
  let w := a ^ (L + 1)
  let width := 4 * b ^ L
  have hb' : 0 < b := by omega
  have ha : 0 < a := by omega
  have hU : 0 < U := germ_scale_pos hB _ _
  have huS : U ∈ S u hu := scale_mem hB u hu _
  have hwidth : 0 < width := Nat.mul_pos (by decide) (pow_pos hb' _)
  have hw : 0 < w := pow_pos ha _
  have htiny : ∀ y : H, y ∈ S u hu → |U * y| < 1 := tiny hB u hu _ (pow_pos hb' _)
  have hrs := Fr_le_S u hu E
  obtain ⟨f,hf,z,hz,hblock⟩ := block hB hu hp hab hb hlim E L huS
  obtain ⟨c,hc,hc0,he⟩ := offset_factor hB hu hp hb hlim E (L := L) (j := L + 1) le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at he
  obtain ⟨x,hx,hxi,hx0,htail⟩ := tail_scaled hB u hu hp (L + 1)
  have hm := (S u hu).mul_mem (hrs hc) hx
  have hi : (c * x)⁻¹ ∈ S u hu := by
    rw [mul_inv]
    exact (S u hu).mul_mem (inv_Fr_mem_S hc hc0) hxi
  obtain ⟨h1,h2,h3⟩ := perturb_unit hu htiny huS hm hi (mul_ne_zero hc0 hx0) hz
  have split : mk (tail B u) - (mk fun k => ∑ j ∈ Finset.range (L + 1), term B u (k + j)) =
      mk (fun k => tail B u (k + (L + 1))) := by
    rw [← map_sub]
    apply congrArg mk
    funext k
    exact tail_window hB u hu hp k (L + 1)
  have hY : mk (tail B u) - f.eval (U ^ b) = U ^ w * (c * x + U * z) := by
    rw [← sub_add_sub_cancel (mk (tail B u)) 
      (mk fun k => ∑ j ∈ Finset.range (L + 1), term B u (k + j))
      (f.eval (U ^ b)), split, htail, he, hblock]
    change U ^ w * c * x + U ^ (w + 1) * z = _
    ring
  exact noncancel (Fr u hu E) (S u hu) hrs (fun _ hx h => inv_Fr_mem_S hx h)
    htiny hU huS hb' hw hD hwidth (residue_gap hb hcop L) hgap f hf hY h1 h2 h3

/-- Un multiplicador subexponencial simultáneo deja orden y no anulación intactos. -/
theorem auxiliary {B : ℕ} (hB : 2 ≤ B) {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    {a b : ℕ} (hab : b < a) (hb : 2 ≤ b) (hcop : a.Coprime b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)))
    (E : Subfield ℝ) [NumberField E]
    {D L : ℕ} (hD : 0 < D) (hgap : b * (D ^ 2 * (4 * b ^ L)) < a ^ (L + 1)) :
    let U := mk fun k => t B ^ (u k / b ^ (L + 1))
    ∃ P : Fin (D * (4 * b ^ L)) → Fin (D + 1) → H, (∀ i j, P i j ∈ R u hu E) ∧
      let z := Kepler.Fib.evalAux P (U ^ b) (mk (tail B u))
      z ≠ 0 ∧ ∃ v ∈ S u hu, z = U ^ (b * (D ^ 2 * (4 * b ^ L))) * v := by
  let U := mk fun k => t B ^ (u k / b ^ (L + 1))
  obtain ⟨P,hP,hne,v,hv,he⟩ := auxiliary_raw hB hu hp hab hb hcop hlim E hD hgap
  obtain ⟨d,hd,hd0,hdP⟩ := clear_aux hP
  let T := fun i j => d * P i j
  have exp : Kepler.Fib.evalAux T (U ^ b) (mk (tail B u)) =
      d * Kepler.Fib.evalAux P (U ^ b) (mk (tail B u)) := by
    simp only [Kepler.Fib.evalAux, T, Finset.mul_sum, mul_assoc]
  refine ⟨T,hdP,?_,d*v,mul_mem (R_le_S u hu E hd) hv,?_⟩
  · rw [exp]
    exact mul_ne_zero hd0 hne
  · rw [exp, he, mul_left_comm]

end Kepler.Lambert
