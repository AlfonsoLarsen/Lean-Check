module
public import AI.Obstruction

/-!
Dyadic saturation for the prefix field.

A quadratic step can only add the order of the square root being adjoined.
We prove this directly at the level of initial terms, without passing to a
completion or choosing a value group.  The finite degree obstruction gives
a uniform bound on the dyadic denominators already present in the prefix field.
-/

@[expose] public section
open Filter Kepler.Moving Star Seam SeamAI
namespace RowAI
noncomputable section

private lemma quad_form {K : Type} [Field K] (F : Subfield K)
    {z y : K} (hz : z ^ 2 ∈ F)
    (hy : y ∈ Subfield.closure ((F : Set K) ∪ {z})) :
    ∃ a ∈ F, ∃ b ∈ F, y = a + b * z := by
  by_cases hin : z ∈ F
  · have hle : Subfield.closure ((F : Set K) ∪ {z}) ≤ F := by
      apply Subfield.closure_le.mpr
      rintro x (hx|hx)
      · exact hx
      · rwa [Set.mem_singleton_iff.mp hx]
    exact ⟨y,hle hy,0,F.zero_mem,by simp⟩
  induction hy using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨x,hx,0,F.zero_mem,by simp⟩
    · exact ⟨0,F.zero_mem,1,F.one_mem,by simpa using Set.mem_singleton_iff.mp hx⟩
  | one => exact ⟨1,F.one_mem,0,F.zero_mem,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨c,hc,d,hd,rfl⟩ := hy
    exact ⟨a+c, F.add_mem ha hc, b+d, F.add_mem hb hd, by ring⟩
  | neg x _ hx =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    exact ⟨-a, F.neg_mem ha, -b, F.neg_mem hb, by ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨c,hc,d,hd,rfl⟩ := hy
    exact ⟨a*c+b*d*z^2, F.add_mem (F.mul_mem ha hc) (F.mul_mem (F.mul_mem hb hd) hz),
      a*d+b*c, F.add_mem (F.mul_mem ha hd) (F.mul_mem hb hc), by ring⟩
  | inv x _ hx =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    by_cases hb0 : b = 0
    · exact ⟨a⁻¹,F.inv_mem ha,0,F.zero_mem,by simp [hb0]⟩
    have h0 : a - b*z ≠ 0 := by
      intro h
      apply hin
      have he : a / b = z := by rw [sub_eq_zero.mp h, mul_div_cancel_left₀ _ hb0]
      exact he ▸ F.div_mem ha hb
    let v := a^2-b^2*z^2
    have hv : v ∈ F := F.sub_mem (F.pow_mem ha _) (F.mul_mem (F.pow_mem hb _) hz)
    refine ⟨a/v,F.div_mem ha hv,-b/v,F.div_mem (F.neg_mem hb) hv,?_⟩
    have he : v = (a-b*z)*(a+b*z) := by unfold v; ring
    rw [show a/v + -b/v*z = (a-b*z)/v by ring, he, div_mul_eq_div_div,
      div_self h0, one_div]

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

private lemma reflect_unit (g : Frame U u) {x : H U E} (hx : x ∉ S g E) :
    2 - x⁻¹ ∈ S g E ∧ (2 - x⁻¹)⁻¹ ∈ S g E ∧ 2 - x⁻¹ ≠ 0 := by
  let := signs_charZero U E
  have h2 : (2 : H U E) ∈ subK g E := by
    simp
  have hS : (subK g E).toSubring ≤ S g E := R_le_S g
  have hi := hS ((subK g E).inv_mem h2)
  refine ⟨(S g E).sub_mem (hS h2) (inv_small g hx), ?_⟩
  rcases growth_dichotomy g (-(x⁻¹ / 2)) with ⟨_,h⟩|⟨h,h'⟩
  · exfalso
    apply hx
    have he : (-(x⁻¹ / 2))⁻¹ * -(2:H U E)⁻¹ = x := by
      rw [inv_neg, inv_div, div_inv_eq_mul, neg_mul_neg, mul_comm (2:H U E), mul_assoc,
        mul_inv_cancel₀ (by norm_num : (2:H U E) ≠ 0), mul_one]
    rw [← he]
    exact (S g E).mul_mem h ((S g E).neg_mem hi)
  · rw [show 2-x⁻¹ = (2:H U E)*(1+ -(x⁻¹/2)) by ring]
    exact ⟨by rw [mul_inv_rev]; exact (S g E).mul_mem h' hi, mul_ne_zero (by norm_num) h⟩

/-- When a sum in a quadratic extension cancels, reflection changes it
by a unit to an element of the base field. -/
private lemma quad_step (g : Frame U u) (F : Subfield (H U E))
    {t z : H U E} {d e : ℕ} (ht : t ∈ S g E) (ht0 : t ≠ 0)
    (htiny : ∀ v ∈ S g E, t*v ≠ -1)
    (hz : z ^ 2 ∈ F) (hzi : Initial (S g E) t e z) (he : d ∣ e)
    (hf : ∀ (w : ℕ) (y : H U E), y ∈ F → Initial (S g E) t w y → d ∣ w)
    (w : ℕ) (y : H U E) (hy : y ∈ Subfield.closure ((F : Set (H U E)) ∪ {z}))
    (hiy : Initial (S g E) t w y) : d ∣ w := by
  have h0 := Seam.initial_ne_zero hiy ht0 htiny
  obtain ⟨a,ha,b,hb,eq⟩ := quad_form F hz hy
  by_cases hav : a / y ∈ S g E
  · rcases growth_dichotomy g (-(a/y)) with ⟨h,h'⟩ | ⟨h,h'⟩
    · rw [neg_ne_zero] at h
      rw [inv_neg] at h'
      have hh := Star.initial_mul hiy hav (neg_mem_iff.mp h') h
      rw [div_mul_cancel₀ _ h0] at hh
      exact hf w a ha hh
    · have hh := Star.initial_mul hiy
        ((S g E).add_mem (S g E).one_mem ((S g E).neg_mem hav)) h' h
      rw [add_mul, one_mul, neg_mul, div_mul_cancel₀ _ h0, eq, add_neg_cancel_comm] at hh
      have hmul := Seam.initial_shift' hzi hh ht
      rw [mul_assoc, ← pow_two] at hmul
      exact (Nat.dvd_add_left he).mp (hf _ _ (F.mul_mem hb hz) hmul)
  · obtain ⟨hc,hc',hc0⟩ := reflect_unit g hav
    have ha0 : a ≠ 0 := by
      intro e
      exact hav (by rw [e,zero_div]; exact (S g E).zero_mem)
    have hh := Star.initial_mul hiy hc hc' hc0
    have hid : (2 - (a / y)⁻¹) * y = (a^2 - b^2 * z^2) / a := by
      rw [inv_div,eq]
      field_simp
      ring
    rw [hid] at hh
    exact hf _ _ (F.div_mem (F.sub_mem (F.pow_mem ha _) (F.mul_mem (F.pow_mem hb _) hz)) ha) hh

private lemma grid_dyadic (g : Frame U u) (ha : α ≠ 0)
    {i J : ℕ} (hi : i ≤ J) :
    ∃ c ∈ subK g E, c ≠ 0 ∧
      scale U α u (2^i) = scale U α u (2^J) ^ (2^(J-i)) * c := by
  have h := grid_scale g ha (pow_pos (by decide : (0 : ℕ)<2) i)
    (pow_pos (by decide : (0 : ℕ)<2) (J-i))
  rwa [← pow_add, Nat.add_sub_of_le hi] at h

private lemma grid_initial (g : Frame U u) (ha : α ≠ 0)
    {i J : ℕ} (hi : i ≤ J) :
    Initial (S g E) (scale U α u (2^J)) (2^(J-i)) (scale U α u (2^i)) := by
  have hS : (subK g E).toSubring ≤ S g E := R_le_S g
  obtain ⟨c,hc,hc0,he⟩ := grid_dyadic g ha hi
  exact ⟨c,hS hc,hc0,hS ((subK g E).inv_mem hc),0,(S g E).zero_mem,
    by rw [mul_zero,add_zero]; exact he⟩

private lemma grid_square (g : Frame U u) (ha : α ≠ 0)
    {F : Subfield (H U E)} (hk : subK g E ≤ F) {i : ℕ} (hi : scale U α u (2^i) ∈ F) :
    scale U α u (2^(i+1)) ^ 2 ∈ F := by
  obtain ⟨c,hc,hc0,he⟩ := grid_scale g ha
    (pow_pos (by decide : (0 : ℕ)<2) i) (by decide : 0 < 2)
  rw [he] at hi
  rw [pow_succ (2:ℕ) i]
  simpa only [mul_div_cancel_right₀ _ hc0] using F.div_mem hi (hk hc)

private lemma initial_even_prev (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    {i w : ℕ} {y : H U E} (hi : Initial (S g E) (scale U α u (2^(i+1))) (2*w) y) :
    Initial (S g E) (scale U α u (2^i)) w y := by
  let t := scale U α u (2^(i+1))
  have hs : Stable (S g E) t := stable_scale g ha ha1 (pow_pos (by decide : (0:ℕ)<2) _)
  have hS : (subK g E).toSubring ≤ S g E := R_le_S g
  obtain ⟨c,hc,hc0,he⟩ := grid_scale g ha
    (pow_pos (by decide : (0 : ℕ)<2) i) (by decide : 0 < 2)
  rw [← pow_succ] at he
  obtain ⟨a,haS,ha0,hai,v,hv,hy⟩ := hi
  have hdiff : Scaled (S g E) t 1 (a+t*v-a) :=
    ⟨v,hv,by rw [add_sub_cancel_left,pow_one]⟩
  obtain ⟨hne,hinv⟩ := hs.unit hdiff hai ha0
  refine ⟨(a+t*v)/(c^w), ?_, div_ne_zero hne (pow_ne_zero w hc0), ?_,
    0,(S g E).zero_mem, ?_⟩
  · rw [div_eq_mul_inv]
    exact (S g E).mul_mem ((S g E).add_mem haS ((S g E).mul_mem (scale_S g ha1 _) hv))
      (hS ((subK g E).inv_mem ((subK g E).pow_mem hc _)))
  · rw [inv_div,div_eq_mul_inv]
    exact (S g E).mul_mem (hS ((subK g E).pow_mem hc _)) hinv
  · rw [hy,mul_zero,add_zero,he,mul_pow,← pow_mul,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero w hc0)]

private lemma odd_obstruction (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    {m : ℕ} {R : Subfield (H U E)} (hk : subK g E ≤ R) (hS : R.toSubring ≤ S g E)
    (T : IntermediateField (Subfield.closure ((R : Set (H U E)) ∪ {scale U α u (2^m)}))
      (H U E)) [Module.Finite (Subfield.closure ((R : Set (H U E)) ∪ {scale U α u (2^m)})) T]
    {J : ℕ} (hm : m ≤ J)
    (hdeg : Module.finrank (Subfield.closure ((R : Set (H U E)) ∪
      {scale U α u (2^m)})) T < 2^(J-m))
    {w : ℕ} (hw : ¬2 ∣ w)
    (y : H U E) (hy : y ∈ T) (hiy : Initial (S g E) (scale U α u (2^J)) w y) :
    False := by
  let B := Subfield.closure ((R : Set (H U E)) ∪ {scale U α u (2^m)})
  let X := scale U α u (2^J)
  let d := 2^(J-m)
  have hd : 0 < d := pow_pos (by decide : (0 : ℕ)<2) _
  have hcop : d.Coprime w := (Nat.prime_two.coprime_iff_not_dvd.mpr hw).pow_left _
  obtain ⟨c,hc,_,he⟩ := grid_dyadic g ha hm
  have hsub : B ≤ Subfield.closure ((R : Set (H U E)) ∪ {X^d}) := by
    apply Subfield.closure_le.mpr
    rintro x (hx|hx)
    · exact Subfield.subset_closure (Or.inl hx)
    · change x = scale U α u (2^m) at hx
      rw [hx,he]
      exact Subfield.mul_mem _ (Subfield.subset_closure (Or.inr rfl))
        (Subfield.subset_closure (Or.inl (hk hc)))
  have htiny := scale_tiny g ha ha1 (pow_pos (by decide : (0 : ℕ)<2) J)
  have hs := stable_scale g ha ha1 (pow_pos (by decide : (0 : ℕ)<2) J)
  have hu : X ∈ S g E := scale_S g ha1 _
  have hX : X ≠ 0 := scale_ne ha _
  have hb' := initial_baseField hS hX hu hs hd
  exact index_not_mem hX hu htiny hcop hd B
    (fun c hmem => hb' c (hsub hmem)) y hiy T hdeg hy

/-- First bound the dyadic denominators already in the finite extension. -/
private lemma old_orders (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    {m : ℕ} {R : Subfield (H U E)} (hk : subK g E ≤ R) (hS : R.toSubring ≤ S g E)
    (T : IntermediateField (Subfield.closure ((R : Set (H U E)) ∪ {scale U α u (2^m)}))
      (H U E)) [Module.Finite (Subfield.closure ((R : Set (H U E)) ∪ {scale U α u (2^m)})) T] :
    ∀ᶠ L : ℕ in atTop, ∀ J : ℕ, L ≤ J → ∀ (w : ℕ) (y : H U E),
      y ∈ T → Initial (S g E) (scale U α u (2^J)) w y → 2^(J-L) ∣ w := by
  let B := Subfield.closure ((R : Set (H U E)) ∪ {scale U α u (2^m)})
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Module.finrank B T) (by decide : 1 < (2:ℕ))
  filter_upwards [eventually_ge_atTop (m+n)] with L hL
  intro J
  induction J with
  | zero =>
    intro _ w _ _ _
    simp
  | succ J ih =>
    intro hJ w y hy hi
    by_cases hj : L ≤ J
    · have hd : Module.finrank B T < 2^(J+1-m) :=
        lt_trans hn (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) (by omega))
      have he : 2 ∣ w := by
        by_contra ho
        exact odd_obstruction g ha ha1 hk hS T (J := J+1) (by omega) hd ho y hy hi
      obtain ⟨v,rfl⟩ := he
      have hv := ih hj v y hy (initial_even_prev g ha ha1 hi)
      rw [show J.succ-L = J-L+1 by omega, Nat.pow_succ']
      exact Nat.mul_dvd_mul_left 2 hv
    · rw [show J.succ-L = 0 by omega, pow_zero]
      exact one_dvd _

/-- Adjoin the successive square roots only up to L. Every such step
preserves divisibility by the same fixed power of two at scale J. -/
private lemma new_orders (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (T : Subfield (H U E)) (hk : subK g E ≤ T) {m L J : ℕ}
    (hm : scale U α u (2^m) ∈ T) (hL : L ≤ J)
    (hold : ∀ (w : ℕ) (y : H U E), y ∈ T →
      Initial (S g E) (scale U α u (2^J)) w y → 2^(J-L) ∣ w) :
    ∀ i : ℕ, i ≤ L → ∀ (w : ℕ) (y : H U E),
      y ∈ Subfield.closure ((T : Set (H U E)) ∪ {scale U α u (2^i)}) →
      Initial (S g E) (scale U α u (2^J)) w y → 2^(J-L) ∣ w := by
  intro i
  induction i with
  | zero =>
    intro _ w y hy iy
    have h0 : scale U α u (2^0) ∈ T := by
      obtain ⟨c,hc,_,he⟩ := grid_dyadic g ha (Nat.zero_le m)
      rw [he]
      exact T.mul_mem (T.pow_mem hm _) (hk hc)
    have hle : Subfield.closure ((T : Set (H U E)) ∪ {scale U α u (2^0)}) ≤ T := by
      apply Subfield.closure_le.mpr
      rintro x (hx|hx)
      · exact hx
      · rw [Set.mem_singleton_iff.mp hx]
        exact h0
    exact hold w y (hle hy) iy
  | succ i ih =>
    intro hi w y hy iy
    let F := Subfield.closure ((T : Set (H U E)) ∪ {scale U α u (2^i)})
    let z := scale U α u (2^(i+1))
    have hTF : T ≤ F := fun _ hx => Subfield.subset_closure (Or.inl hx)
    have ht : scale U α u (2^i) ∈ F := Subfield.subset_closure (Or.inr rfl)
    have hzz : z^2 ∈ F := grid_square g ha (hk.trans hTF) ht
    have hz := grid_initial g ha (show i+1 ≤ J by omega)
    have hdiv : (2:ℕ)^(J-L) ∣ 2^(J-(i+1)) := Nat.pow_dvd_pow 2 (by omega)
    have hle : Subfield.closure ((T : Set (H U E)) ∪ {z}) ≤
        Subfield.closure ((F : Set (H U E)) ∪ {z}) := by
      apply Subfield.closure_le.mpr
      rintro x (hx|hx)
      · exact Subfield.subset_closure (Or.inl (hTF hx))
      · exact Subfield.subset_closure (Or.inr hx)
    exact quad_step g F (scale_S g ha1 _) (scale_ne ha _)
      (scale_tiny g ha ha1 (pow_pos (by decide : (0:ℕ)<2) J)) hzz hz hdiv
      (ih (by omega)) w y (hle hy) iy

/-- Saturation at dyadic scales. The field T is chosen before L and J.
A nonzero leading term in T adjoined with the L-th scale must, in the
coordinates of any finer scale J, have order divisible by 2^(J-L). -/
theorem rows_saturation {ι : Type} (g : Frame U u) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (Z : ι → H U E) {m : ℕ} (h : Rooms (subK g E) (S g E) (scale U α u (2^m)) Z) :
    ∃ T : Subfield (H U E), subK g E ≤ T ∧ (∀ j, Z j ∈ T) ∧
      ∀ᶠ L : ℕ in atTop, ∀ J : ℕ, L ≤ J → ∀ w : ℕ, ¬ 2^(J-L) ∣ w →
        ∀ y ∈ Subfield.closure ((T : Set (H U E)) ∪ {scale U α u (2^L)}),
          ¬ Initial (S g E) (scale U α u (2^J)) w y := by
  obtain ⟨R,hKR,hrs,T,ht,hZ⟩ := h
  let B := Subfield.closure ((R : Set (H U E)) ∪ {scale U α u (2^m)})
  have hRB : R ≤ B := fun _ hx => Subfield.subset_closure (Or.inl hx)
  have hXB : scale U α u (2^m) ∈ B := Subfield.subset_closure (Or.inr rfl)
  have hBT : B ≤ T.toSubfield := fun x hx => T.algebraMap_mem (⟨x,hx⟩ : B)
  have hk : subK g E ≤ T.toSubfield := hKR.trans (hRB.trans hBT)
  refine ⟨T.toSubfield, hk, hZ, ?_⟩
  filter_upwards [old_orders g ha ha1 hKR hrs T] with L hOld
  intro J hJ w hdiv y hy iy
  exact hdiv (new_orders g ha ha1 T.toSubfield hk (hBT hXB) hJ (hOld J hJ)
    L le_rfl w y hy iy)

end
end RowAI
