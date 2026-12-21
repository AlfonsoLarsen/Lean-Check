module
public import Rows.Compression
public import Rows.Saturation
public import Rows.Separate
public import Rows.Evaluate
public import Rows.Collision
public import Rows.Reduce
public import Rows.Fibonacci
public import AI.ManyFinish

/-!
Independence of the full countable family of rows. The filling sequence is
the same for every row. No independence of the limiting ratios is assumed.
-/
@[expose] public section
open Filter Topology Seam SeamAI Kepler.Moving
namespace RowAI
noncomputable section

private lemma large_cut (R : Ratio) (N M : ℕ) :
    ∀ᶠ L : ℕ in atTop, (N:ℝ) < ((R.p:ℝ)/R.q)^L ∧ N * R.q^(L+M) + 1 < R.p^L := by
  have hq := R.qpos
  have ht := tendsto_pow_atTop_atTop_of_one_lt R.gt
  filter_upwards [ht.eventually (eventually_gt_atTop (N:ℝ)),
    ht.eventually (eventually_gt_atTop (((N:ℝ)+1)*R.q^M))] with L hN h
  refine ⟨hN, ?_⟩
  change ((N:ℝ)+1)*R.q^M < ((R.p:ℝ)/R.q)^L at h
  rw [div_pow, lt_div_iff₀ (by positivity), mul_assoc, ← pow_add, Nat.add_comm M L] at h
  have hh : (N+1)*R.q^(L+M) < R.p^L := by exact_mod_cast h
  rw [Nat.add_mul, one_mul] at hh
  exact lt_of_le_of_lt (Nat.add_le_add_left (pow_pos R.qpos (L+M)) _) hh

variable {E : Subfield ℂ} [NumberField E] {α : E} {u : ℕ → ℕ}
    {ι : Type} [Fintype ι]

set_option maxHeartbeats 2400000 in
/-- No polynomial vanishes on any list of distinct positive row indices. -/
theorem row_nonvanishing (R : Ratio) (ha : α ≠ 0) (ha1 : ‖(α:ℂ)‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 2 ≤ u k)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((R.p:ℝ)/R.q)))
    (s : ι → ℕ) (hs : ∀ i, 0 < s i) (hinj : Function.Injective s)
    (F : MvPolynomial ι ℚ) (hF0 : F ≠ 0) :
    MvPolynomial.aeval (fun i => rowValue (α:ℂ) u (s i)) F ≠ 0 := by
  classical
  have hq := R.qpos
  intro hF
  obtain ⟨U,g,J,hRooms⟩ := rows_rooms R ha ha1 hu hp hl s hs
    (fun t _ => rowPref_budget R α hp hl t) (fun _ ht => rowPref_bound ha1 hu hp ht)
  obtain ⟨T,hBT,hZ,hSat⟩ := rows_saturation R g ha ha1
    (fun i => Seam.mk U (rowPref α u (s i))) hRooms
  let p : ↥(F.support) → ι →₀ ℕ := Subtype.val
  obtain ⟨b,μ,ν,N,hμ,hν,hne,hrel,hmin⟩ :=
    row_minimal R g ha ha1 hp hl s hs p (row_relation R g ha ha1 hp hl s hs F hF0 hF)
  have hneq : p ν ≠ p μ := fun h => hne (Subtype.ext h)
  obtain ⟨M,hdet⟩ := (row_collision R ha ha1 s hs hinj (p ν) (p μ) hneq).exists
  obtain ⟨L,hsat,hN,hgap⟩ := (hSat.and (large_cut R N M)).exists
  let T' := Subfield.closure ((T : Set (H U E)) ∪ {scale U α u (R.q^L)})
  have hTT : T ≤ T' := fun _ hx => Subfield.subset_closure (Or.inl hx)
  have hBT' : subK g E ≤ T' := hBT.trans hTT
  have ht : scale U α u (R.q^L) ∈ T' := Subfield.subset_closure (Or.inr rfl)
  have hmon (i : ↥(F.support)) : rowMono U α u s (p i) L ∈ T' :=
    rowMono_mem R g ha hl s (p i) L T' hBT' (fun j => hTT (hZ j)) ht
  let A := fun i => rowMono U α u s (p i) L / rowMono U α u s (p μ) L
  have hAT (i) : A i ∈ T' := T'.div_mem (hmon i) (hmon μ)
  have hAS (i) : A i ∈ S g E := by
    unfold A
    rw [div_eq_mul_inv]
    exact (S g E).mul_mem (rowMono_unit g ha1 hp s hs (p i) L).1
      (rowMono_unit g ha1 hp s hs (p μ) L).2.2
  obtain ⟨P,hP,hdetP,heval⟩ := evaluated_relation R g ha ha1 hp hl s hs p b μ ν hν hrel L M hdet
  obtain ⟨w,hw,y,hy,hi⟩ := separate_rows (subK g E) T' (S g E) hBT' (R_le_S g)
    (fun _ h => inv_small g h) (scale U α u (R.q^(L+M))) (scale_ne ha _) (scale_S g ha1 _)
    (R.p^L) (R.q^M) (R.p^M) (N*R.q^(L+M)) hgap (row_grid_mem R g ha L M T' hBT' ht)
    A hAT hAS b μ hμ
    (fun d hd hs' hd' => hmin L hN d hd hs' (restore_scale g ha (by positivity) hd'))
    P hP hdetP heval
  apply hsat (L+M) (by omega) (R.p^L*w) _ y hy hi
  rw [Nat.add_sub_cancel_left]
  have hcop := (R.cop.pow_left M).pow_right L
  exact fun h => hw (hcop.dvd_mul_left.mp h)

/-- Independence for a common algebraic base in the punctured unit disk. -/
theorem rows_algebraicIndependent (R : Ratio) {z : ℂ}
    (hz : IsAlgebraic ℚ z) (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 2 ≤ u k)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((R.p:ℝ)/R.q))) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i : ℕ => rowValue z u (i+1)) := by
  rw [← Algebra.IsAlgebraic.algebraicIndependent_iff ℚ _]
  by_contra h
  obtain ⟨t,_,F,hF0,hF,_⟩ := active_relation h
  let A := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  let : FiniteDimensional ℚ A := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  let K := A.toSubfield
  let : NumberField K := (show NumberField A from {})
  let x : K := ⟨z,IntermediateField.mem_adjoin_simple_self ℚ z⟩
  have hx : x ≠ 0 := fun e => hz0 (congrArg K.subtype e)
  exact row_nonvanishing R hx hz1 hu hp hl (fun i : t => i.val+1) (fun i => Nat.succ_pos _)
    (fun _ _ e => Subtype.ext (Nat.succ.inj e)) F hF0 hF

/-- The products with numerator F_(12i)^2, indexed by all positive i,
are jointly algebraically independent over the algebraic numbers. -/
theorem fibonacci_rows_algebraicIndependent (R : Ratio)
    (hu : StrictMono u) (hp : ∀ k, 2 ≤ u k)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((R.p:ℝ)/R.q))) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i : ℕ => fibRow u (i+1)) :=
  fibRows_of_masks u hp (rows_algebraicIndependent R fibQ_alg fibQ_ne fibQ_norm hu hp hl)

/-- Explicit rational-ratio statement for the general algebraic base. -/
theorem rows_PQ (P Q : ℕ) (hq : 2 ≤ Q) (hpq : Q < P) (hcop : P.Coprime Q)
    {z : ℂ} (hz : IsAlgebraic ℚ z) (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1)
    (hu : StrictMono u) (hp : ∀ k, 2 ≤ u k)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((P:ℝ)/Q))) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i : ℕ => rowValue z u (i+1)) :=
  rows_algebraicIndependent ⟨P,Q,hq,hpq,hcop.symm⟩ hz hz0 hz1 hu hp hl

/-- Explicit rational-ratio statement for the countable family of Fibonacci products. -/
theorem fibonacci_rows_PQ (P Q : ℕ) (hq : 2 ≤ Q) (hpq : Q < P) (hcop : P.Coprime Q)
    (hu : StrictMono u) (hp : ∀ k, 2 ≤ u k)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((P:ℝ)/Q))) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i : ℕ => fibRow u (i+1)) :=
  fibonacci_rows_algebraicIndependent ⟨P,Q,hq,hpq,hcop.symm⟩ hu hp hl

end
end RowAI
