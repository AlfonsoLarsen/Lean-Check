module

public import Seam.ReturnsStep
public import Seam.Jumps

/-! # Exclusión de las relaciones sincronizadas para razón no entera -/

@[expose] public section
open Filter Topology

namespace Seam

/-- Una relación finita no trivial entre las potencias sincronizadas no puede
anularse a partir de cierto índice. No se exige algebraicidad de la base. -/
theorem no_relation {a b : ℕ} (hab : b < a) (hb : 2 ≤ b) (hc : a.Coprime b)
    {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    {α : ℂ} (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (I : Finset ℕ) (m : ℕ → ℕ) (c : ℕ → ℂ) (h0 : 0 ∈ I)
    (hpos : ∀ i ∈ I, 0 < m i) (hc0 : ∀ i ∈ I, c i ≠ 0)
    (heq : ∀ i ∈ I, m i * a ^ i = m 0 * b ^ i)
    (hs : ∀ᶠ k in atTop, ∑ i ∈ I, c i * α ^ (m i * u (k+i)) = 0) : False := by
  let L := I.max' ⟨0, h0⟩
  have hm (i : ℕ) (hi : i ∈ I) : i ≤ L := I.le_max' i hi
  have hjump := relation_jumps hb ha0 ha1 I m c h0 hpos hc0 heq hs hm
  have hL : 1 ≤ L := by
    obtain ⟨_, hj⟩ := hjump
    obtain ⟨_, _, h₁, h₂, _⟩ := hj.exists
    exact h₁.trans h₂
  have hdet := relation_determinism hb ha0 ha1 I m c hpos hc0 heq hs hL (I.max'_mem _) hm
  exact jumps_false hb hab hc hu hp hlim hL hjump hdet

end Seam
