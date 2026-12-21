module

public import V2.Cancel
public import V2.Evaluate
public import V2.Block
public import V2.Unit

/-! The exponent of the first omitted term does not belong to the block lattice. -/

@[expose] public section

open Filter Topology Kepler.Fib
namespace Kepler.Moving

theorem auxiliary {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    {a b : ℕ} (hab : b < a) (hb : 2 ≤ b) (hcop : a.Coprime b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)))
    {E : Subfield ℝ} [NumberField E] (htE : t ∈ E)
    {D L : ℕ} (hD : 0 < D) (hgap : b * (D ^ 2 * (4 * b ^ L)) < a ^ (L + 1)) :
    let U := mk fun k => t ^ (u k / b ^ (L + 1))
    ∃ P : Fin (D * (4 * b ^ L)) → Fin (D + 1) → H, (∀ i j, P i j ∈ R u hu E) ∧
      let z := evalAux P (U ^ b) (mk (tail u))
      z ≠ 0 ∧ ∃ v ∈ S u hu, z = U ^ (b * (D ^ 2 * (4 * b ^ L))) * v := by
  let U := mk fun k => t ^ (u k / b ^ (L + 1))
  let w := a ^ (L + 1)
  let B := 4 * b ^ L
  have hb' : 0 < b := by omega
  have ha : 0 < a := by omega
  have hU : 0 < U := germ_scale_pos _ _
  have huS : U ∈ S u hu := scale_mem u hu _
  have hB : 0 < B := Nat.mul_pos (by decide) (pow_pos hb' _)
  have hw : 0 < w := pow_pos ha _
  have htiny : ∀ y : H, y ∈ S u hu → |U * y| < 1 := tiny u hu _ (pow_pos hb' _)
  have hrs := R_le_S u hu E
  obtain ⟨f,hf,z,hz,hblock⟩ := block hu hp hab hb hlim htE L huS
  obtain ⟨c,hc,hc0,he⟩ := offset_factor hu hp hb hlim htE (L := L) (j := L + 1) le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at he
  obtain ⟨x,hx,hxi,hx0,htail⟩ := tail_scaled u hu hp (L + 1)
  have hm := (S u hu).mul_mem (hrs hc) hx
  have hi : (c * x)⁻¹ ∈ S u hu := by
    rw [mul_inv]
    exact (S u hu).mul_mem (inv_mem_S hc hc0) hxi
  obtain ⟨h1,h2,h3⟩ := perturb_unit hu htiny huS hm hi (mul_ne_zero hc0 hx0) hz
  have split : mk (tail u) - (mk fun k => ∑ j ∈ Finset.range (L + 1), term u (k + j)) =
      mk (fun k => tail u (k + (L + 1))) := by
    rw [← map_sub]
    apply congrArg mk
    funext k
    exact tail_window u hu k (L + 1)
  have hY : mk (tail u) - f.eval (U ^ b) = U ^ w * (c * x + U * z) := by
    rw [← sub_add_sub_cancel (mk (tail u)) (mk fun k => ∑ j ∈ Finset.range (L + 1), term u (k + j))
      (f.eval (U ^ b)), split, htail, he, hblock]
    change U ^ w * c * x + U ^ (w + 1) * z = _
    ring
  exact noncancel (R u hu E) (S u hu) hrs (fun _ hx h => inv_mem_S hx h)
    htiny hU huS hb' hw hD hB (residue_gap hb hcop L) hgap f hf hY h1 h2 h3

end Kepler.Moving
