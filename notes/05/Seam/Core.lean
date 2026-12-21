module

public import Seam.Join
public import Seam.Remainder

/-! The direct one-variable argument. No assumption on the growth of
the other embeddings of the base is made. -/
@[expose] public section
open Filter Topology
namespace Seam

theorem core_proof : Core := by
  intro E inst a b hab hb _hc u hu hp hl α ha ha1 s z c h hwit
  obtain ⟨D,hD,hbar⟩ := barrier ha ha1 (part s z) h.height
  obtain ⟨L,J,d,W,hL,hgap,hnd,hW,hd,hfreq⟩ := hwit D hD
  obtain ⟨U,g,hne⟩ := select_frame (f := fun k =>
    ∑ p ∈ (box J d).filter (fun p => wt a b J p = W), summand α u c p k) hu hp hfreq
  let emb : E →+* H U E := (mk U).comp (Pi.constRingHom ℕ E)
  let : CharZero (H U E) := ⟨fun {m n} h => Nat.cast_injective (R := E) (emb.injective
    (by rw [map_natCast,map_natCast,h]))⟩
  have hJ : 0 < J := by omega
  have hb0 : 0 < b := by omega
  have hr := R_le_S (E := E) g
  have hinv : ∀ x : H U E, x ∈ R g E → x ≠ 0 → x⁻¹ ∈ S g E :=
    fun _ hx _ => hr (inv_R g hx)
  have hx := scale_S g ha1 (b ^ J)
  obtain ⟨A,hA,he⟩ := shifted_coeffs g ha hb hl hJ d c h.coeff
  have hclass := cluster_ne he hne
  have hrem := scaled_rem g h ha ha1 hb hl hJ hW hd
  rw [← Finset.sum_congr (s₁ := box J d) rfl he] at hrem
  have gap (p : ℕ × ℕ) (hm : p ∈ box J d) (hoff : ¬ b^(J-L) ∣ wt a b J p) :
      b^(J-L) * (D^2 * b^L) < wt a b J p := by
    have hj := (Finset.mem_range.mp (Finset.mem_product.mp hm).1).le
    have hi : 0 < p.2 := Nat.pos_of_ne_zero (fun h0 => hoff (by simp [wt,h0]))
    exact hgap.trans_le (early_weight hab hb hL hi hj hoff)
  obtain ⟨w,hwo,hw,f,hf,hi⟩ := isolate _ _ hr hinv hx _ _ _ hA
    (pow_pos hb0 _) gap hnd hclass hrem
  obtain ⟨P,hP,hz,hz'⟩ := offgrid_aux _ _ hr hinv (scale_tiny g ha ha1 (pow_pos hb0 J))
    (scale_ne ha _) hx (pow_pos hb0 (J-L)) (by omega : 0 < w) hD
    (pow_pos hb0 L) hwo hw f hf hi
  have hc := hbar g (pow_pos hb0 L) (pow_pos hb0 (J-L)) P hP
  dsimp only at hc
  have hm : b^(J-L) * b^L = b^J := by rw [← pow_add,Nat.sub_add_cancel hL.le]
  rw [hm] at hc
  exact hc hz hz'

end Seam
