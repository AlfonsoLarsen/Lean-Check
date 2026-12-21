module
public import Seam.Main

/-! An obstruction for arbitrary rational profiles and algebraic residuals. -/
@[expose] public section
open Seam Filter Topology Kepler.Moving Height
namespace Star
noncomputable section

variable {E : Subfield ℂ} {U : Ultrafilter ℕ} {u : ℕ → ℕ} {α : E}

/-- The leading coefficient is allowed to converge to any nonzero value,
even one outside the number field. -/
theorem unit_lim (g : Frame U u) {v : ℕ → E} {z : ℂ}
    (hv : Tendsto (fun k => (v k : ℂ)) atTop (𝓝 z)) (hz : z ≠ 0) :
    Seam.mk U v ∈ S g E ∧ (Seam.mk U v)⁻¹ ∈ S g E ∧ Seam.mk U v ≠ 0 := by
  have bound {f : ℕ → E} {w : ℂ} (hf : Tendsto (fun k => (f k : ℂ)) atTop (𝓝 w)) :
      Seam.mk U f ∈ S g E :=
    (mem_S _).mpr (slow_const g (‖w‖ + 1)
      ((hf.norm.eventually (ge_mem_nhds (lt_add_one _))).filter_mono g.up))
  refine ⟨bound hv, ?_, ?_⟩
  · change Seam.mk U (fun k => (v k)⁻¹) ∈ S g E
    apply bound (w := z⁻¹)
    simpa only [Subfield.coe_inv] using hv.inv₀ hz
  · intro he
    obtain ⟨k,hk,hn⟩ := ((mk_eq.mp (show Seam.mk U v = Seam.mk U (fun _ => (0:E)) from he)).and
      ((hv.eventually (isOpen_ne.mem_nhds hz)).filter_mono g.up)).exists
    exact hn (show (v k : ℂ) = 0 by rw [hk, Subfield.coe_zero])

theorem default_frame (hu : StrictMono u) (hp : ∀ i, 0 < u i) :
    ∃ U : Ultrafilter ℕ, Frame U u := by
  exact ⟨Ultrafilter.of atTop, Ultrafilter.of_le _, hu, hp⟩

def atom (U : Ultrafilter ℕ) (α : E) (u : ℕ → ℕ) (j : ℕ) :=
  Seam.mk U (fun k => α ^ u (k+j))

lemma atom_lim (α : E) (ha1 : ‖(α:ℂ)‖ < 1) (hu : StrictMono u) (j : ℕ) :
    Tendsto (fun k => ((α ^ u (k+j) : E) : ℂ)) atTop (𝓝 0) := by
  simp only [val_pow]
  exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha1).comp
    (hu.tendsto_atTop.comp (tendsto_add_atTop_nat _))

lemma atom_ne (ha : α ≠ 0) (j : ℕ) : atom U α u j ≠ 0 := by
  intro hz
  obtain ⟨k,hk⟩ := (mk_eq.mp (show Seam.mk U (fun k => α ^ u (k+j)) =
    Seam.mk U (fun _ => (0:E)) from hz)).exists
  exact pow_ne_zero _ ha hk

variable [NumberField E]

/-- A phase may be reindexed before this theorem is applied.
There is no geometric progression assumption on u or v. -/
lemma profile_factor (g : Frame U u) (ha : α ≠ 0) {v : ℕ → ℕ}
    {t w : ℕ} (ht : 0 < t)
    (hl : Tendsto (fun k => (v k : ℝ) / u k) atTop (𝓝 ((w:ℝ)/t))) :
    ∃ c ∈ R g E, c ≠ 0 ∧ Seam.mk U (fun k => α ^ v k) = (scale U α u t)^w * c := by
  let d := fun k => w * (u k / t)
  have h := hl.sub ((quotient_ratio g.mono g.pos ht).const_mul (w:ℝ))
  rw [mul_one_div,sub_self] at h
  have hd : Tendsto (fun k => ((v k:ℝ) - d k) / u k) atTop (𝓝 0) := by
    simpa only [d,Nat.cast_mul,sub_div,mul_div_assoc] using h
  refine ⟨_, shift_R g ha hd, ?_, ?_⟩
  · intro hz
    obtain ⟨k,hk⟩ := (mk_eq.mp (show Seam.mk U (fun k => α ^ v k / α ^ d k) =
      Seam.mk U (fun _ => (0:E)) from hz)).exists
    exact div_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ ha) hk
  · unfold scale
    rw [← map_pow, ← map_mul]
    apply congrArg (Seam.mk U)
    funext k
    simp only [d, Pi.mul_apply, Pi.pow_apply, ← pow_mul, Nat.mul_comm w (u k / t),
      mul_div_cancel₀ _ (pow_ne_zero _ ha)]

/-- A cofinal sequence of such certificates is incompatible with linear height.
All small-height coefficients, frames and grid dimensions may vary with D. -/
theorem escape (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1) (Y : ℕ → E)
    (hy : ∃ C : ℝ, 0 < C ∧ ∀ k, logHeight₁ (Y k) ≤ C * (u k : ℝ))
    (h : ∀ D : ℕ, 0 < D → ∃ (U : Ultrafilter ℕ) (g : Frame U u) (q t w : ℕ),
      0 < q ∧ 0 < t ∧ ¬ t ∣ w ∧ t * (D^2*q) < w ∧
        ∃ f : Polynomial (H U E), (∀ i, f.coeff i ∈ R g E) ∧
          Initial (S g E) (scale U α u (t*q)) w
            (Seam.mk U Y - f.eval ((scale U α u (t*q)) ^ t))) : False := by
  obtain ⟨D,hD,hbar⟩ := barrier ha ha1 Y hy
  obtain ⟨U,g,q,t,w,hq,ht,hnd,hgap,f,hf,hi⟩ := h D hD
  let emb : E →+* H U E := (Seam.mk U).comp (Pi.constRingHom ℕ E)
  let : CharZero (H U E) := ⟨fun {m n} h => Nat.cast_injective (R := E) (emb.injective
    (by rw [map_natCast,map_natCast,h]))⟩
  have hr := R_le_S (E := E) g
  have hinv : ∀ x : H U E, x ∈ R g E → x ≠ 0 → x⁻¹ ∈ S g E :=
    fun _ hx _ => hr (inv_R g hx)
  obtain ⟨P,hP,hz,hz'⟩ := offgrid_aux _ _ hr hinv (scale_tiny g ha ha1 (Nat.mul_pos ht hq))
    (scale_ne ha _) (scale_S g ha1 _) ht (by omega : 0 < w) hD hq hnd hgap f hf hi
  exact hbar g hq ht P hP hz hz'

end
end Star
