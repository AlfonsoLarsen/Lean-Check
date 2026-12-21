module
public import Rows.Basic
public import Rows.Stabilize
public import Rows.Drop
public import Rows.Pole

/-! Exclusion of off-grid relative approximations for arbitrary denominators.
After the minimum number of generators stabilizes, a relative approximation
to an off-grid power would, by Newton lifting, eliminate a generator. -/

@[expose] public section
open Filter Kepler.Moving Star Seam SeamAI
namespace RowAI
noncomputable section
variable {E : Subfield ℂ} {U : Ultrafilter ℕ} {u : ℕ → ℕ} {α : E}

lemma inv_small (g : Frame U u) {x : H U E} (hx : x ∉ S g E) :
    x⁻¹ ∈ S g E := by
  obtain ⟨f,rfl⟩ := rep x
  have hn : ¬ ∀ᶠ k in (U : Filter ℕ), ‖(f k : ℂ)‖ ≤ 1 :=
    fun h => hx ((mem_S _).mpr (slow_const g _ h))
  apply (mem_S g (f := fun k => (f k)⁻¹)).mpr
  apply slow_const g 1
  filter_upwards [Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)] with k hk
  rw [Subfield.coe_inv, norm_inv]
  exact inv_le_one_of_one_le₀ (not_le.mp hk).le

variable [NumberField E]

private lemma grid_change (R : Ratio) (g : Frame U u) (ha : α ≠ 0)
    {i J : ℕ} (hi : i ≤ J) :
    ∃ c ∈ subK g E, c ≠ 0 ∧
      scale U α u (R.q^i) = scale U α u (R.q^J) ^ (R.q^(J-i)) * c := by
  have h := grid_scale g ha (pow_pos R.qpos i) (pow_pos R.qpos (J-i))
  rwa [← pow_add, Nat.add_sub_of_le hi] at h

set_option maxHeartbeats 1400000 in
/-- At every sufficiently late cut L the prefix field extended by the L-th
scale cannot approximate a power at finer cut J to one extra relative order
unless its exponent is divisible by q^(J-L). -/
theorem rows_saturation (R : Ratio) {ι : Type} (g : Frame U u)
    (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (Z : ι → H U E) {m : ℕ} (h : Rooms (subK g E) (S g E) (scale U α u (R.q^m)) Z) :
    ∃ T : Subfield (H U E), subK g E ≤ T ∧ (∀ j, Z j ∈ T) ∧
      ∀ᶠ L : ℕ in atTop, ∀ J : ℕ, L ≤ J → ∀ w : ℕ, ¬ R.q^(J-L) ∣ w →
        ∀ y ∈ Subfield.closure ((T : Set (H U E)) ∪ {scale U α u (R.q^L)}),
          ¬ Scaled (S g E) (scale U α u (R.q^J)) 1 (y / (scale U α u (R.q^J))^w - 1) := by
  classical
  let := signs_charZero U E
  obtain ⟨K,hBK,hKS,T,hfin,hZ⟩ := h
  let t := fun i : ℕ => scale U α u (R.q^i)
  let F := fun i : ℕ => Subfield.closure ((K : Set (H U E)) ∪ {t i})
  have hKF (i : ℕ) : K ≤ F i := fun _ hx => Subfield.subset_closure (Or.inl hx)
  have htf (i : ℕ) : t i ∈ F i := Subfield.subset_closure (Or.inr rfl)
  have htn (i : ℕ) : t i ≠ 0 := scale_ne ha _
  have hts (i : ℕ) : t i ∈ S g E := scale_S g ha1 _
  have hst (i : ℕ) : Stable (S g E) (t i) := stable_scale g ha ha1 (pow_pos R.qpos i)
  have hty (i : ℕ) : ∀ v ∈ S g E, t i*v ≠ -1 := scale_tiny g ha ha1 (pow_pos R.qpos i)
  have hval : ∀ v : H U E, v ∉ S g E → v⁻¹ ∈ S g E := fun _ h => inv_small g h
  have hgrid {i J : ℕ} (hi : i ≤ J) :
      ∃ c ∈ K, c ≠ 0 ∧ t i = t J ^ (R.q^(J-i)) * c := by
    obtain ⟨c,hc,h0,he⟩ := grid_change R g ha hi
    exact ⟨c,hBK hc,h0,he⟩
  have hmono : Monotone F := by
    intro i J hi
    obtain ⟨c,hc,_,he⟩ := hgrid hi
    apply Subfield.closure_le.mpr
    rintro x (hx|hx)
    · exact hKF J hx
    · rw [Set.mem_singleton_iff.mp hx, he]
      exact (F J).mul_mem ((F J).pow_mem (htf J) _) (hKF J hc)
  have hp (i : ℕ) (hi : m ≤ i) : ∀ c ∈ F i, ∃ n : ℕ, t m^n*c ∈ S g E := by
    obtain ⟨b,hb,_,he⟩ := hgrid hi
    exact grid_pole hKS (hts i) (htn i) (hst i) hb he (pow_pos R.qpos _)
  have hFT : F m ≤ T.toSubfield := fun x hx => T.algebraMap_mem (⟨x,hx⟩ : F m)
  have hKT := (hKF m).trans hFT
  obtain ⟨s,⟨a,ha'⟩,hs,hstable⟩ := stable_family (hty m) (F m) T F m rfl hmono hp
  have hint : IsIntegral (F m) a := (IsIntegral.of_finite (F m) (⟨a,hs a ha'⟩ : T)).map T.val
  have hap := integral_pole hval (hts m) (htn m) (hty m) (F m) (hp m le_rfl) a hint
  refine ⟨T.toSubfield, hBK.trans hKT, hZ, ?_⟩
  filter_upwards [hstable] with L hL
  intro J hJ w hw y hy hrel
  let D := Subfield.closure ((T.toSubfield : Set (H U E)) ∪ (F L : Set (H U E)))
  have hTD : T.toSubfield ≤ D := fun _ hx => Subfield.subset_closure (Or.inl hx)
  have hFD : F L ≤ D := fun _ hx => Subfield.subset_closure (Or.inr hx)
  have hyD : y ∈ D := by
    apply Subfield.closure_le.mpr _ hy
    rintro x (hx|hx)
    · exact hTD hx
    · rw [Set.mem_singleton_iff.mp hx]
      exact hFD (htf L)
  let d := R.q^(J-L)
  have hd : 0 < d := pow_pos R.qpos _
  obtain ⟨c,hc,hc0,hcE⟩ := hgrid hJ
  have hpow : t J^d ∈ D := by
    have htl := hFD (htf L)
    rw [hcE] at htl
    simpa only [mul_div_cancel_right₀ _ hc0] using D.div_mem htl (hTD (hKT hc))
  have hit : (t J ^ w)^d ∈ D := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact D.pow_mem hpow _
  have hi : (d : H U E)⁻¹ ∈ S g E := hKS (K.inv_mem (nat_mem K.toSubring d))
  have hnear := recover_atom (hts J) hd hi ((S g E).pow_mem (hts J) w)
    (pow_ne_zero w (htn J)) hit ⟨y,hyD,hrel⟩
  obtain ⟨b,hb,hb0,hbE⟩ := hgrid (hL.1.trans hJ)
  have happrox (n : ℕ) : ∃ z ∈ D, Scaled (S g E) (t m) n (z-t J^w) := by
    obtain ⟨z,hz,_,he⟩ := hnear.2 (R.q^(J-m)*n)
    exact ⟨z,hz,grid_scaled (hts J) (hKS (K.inv_mem hb)) hb0 hbE n he⟩
  have hgap (v : H U E) (hv : v ∈ F L) : ¬ Scaled (S g E) (t J) (w+1) (t J^w-v) := by
    apply grid_gap hKS (htn J) (hts J) (hst J) (hty J) hd hw
    apply Subfield.closure_le.mpr _ hv
    rintro x (hx|hx)
    · exact Subfield.subset_closure (Or.inl hx)
    · rw [Set.mem_singleton_iff.mp hx,hcE]
      exact Subfield.mul_mem _ (Subfield.subset_closure (Or.inr rfl))
        (Subfield.subset_closure (Or.inl hc))
  have hprod := reach_product (htn m) (hTD (show a ∈ T.toSubfield from hs a ha')) hap
    hL.2.1 happrox
  apply hL.2.2 J hJ a ha'
  have he : insert a (↑(s.erase a) : Set (H U E)) = ↑s := by
    rw [← Finset.coe_insert, Finset.insert_erase ha']
  apply drop_one hval (htn m) (htn J) (hts J) (pow_pos R.qpos _) (hKS hb) hbE
    (hmono hJ) (htf J) hgap
  rw [he]
  exact hprod

end
end RowAI
