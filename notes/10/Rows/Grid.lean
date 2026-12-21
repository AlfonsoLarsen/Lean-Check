module
public import Rows.Mono
public import Rows.CompOrbit

/-! Membership of the shifted monomials and the common scale on a finite window. -/
@[expose] public section
open Star Seam SeamAI Kepler.Moving Filter Topology
namespace RowAI
noncomputable section
variable {E : Subfield ℂ} [NumberField E] {α : E} {u : ℕ → ℕ} {U : Ultrafilter ℕ}

/-- The L-th scale and the initial prefixes generate all monomials at cut L. -/
theorem rowMono_mem (R : Ratio) {ι : Type} [Fintype ι] (g : Frame U u) (ha : α ≠ 0)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((R.p:ℝ)/R.q)))
    (s : ι → ℕ) (ν : ι →₀ ℕ) (L : ℕ) (T : Subfield (H U E))
    (hBT : subK g E ≤ T) (hZ : ∀ i, Seam.mk U (rowPref α u (s i)) ∈ T)
    (ht : scale U α u (R.q^L) ∈ T) : rowMono U α u s ν L ∈ T := by
  have haT : Seam.mk U (fun _ => α) ∈ T := hBT (rowZ_const g α)
  have hrow (i : ι) : ∀ j : ℕ, j ≤ L → rowZ U α u s j i ∈ T := by
    intro j
    induction j with
    | zero =>
      intro _
      exact hZ i
    | succ j ih =>
      intro hj
      have hj' : j ≤ L := by omega
      obtain ⟨c,hc,_,he⟩ := grid_atom (A:=R.p) (b:=R.q) g ha R.hq hl hj'
      have hx : atom U α u j ∈ T := by
        rw [he]
        exact T.mul_mem (T.pow_mem ht _) (hBT hc)
      rw [rowZ_step]
      apply T.mul_mem (ih hj')
      unfold rowMask
      exact T.div_mem (T.mul_mem
        (T.sub_mem T.one_mem (T.pow_mem (T.div_mem hx haT) _))
        (T.sub_mem T.one_mem (T.pow_mem (T.mul_mem haT hx) _)))
        (T.pow_mem (T.sub_mem T.one_mem (T.pow_mem hx _)) _)
  change (∏ i, rowZ U α u s L i ^ ν i) ∈ T
  exact T.prod_mem fun i _ => T.pow_mem (hrow i L le_rfl) _

/-- A finite window on the finer grid, with nonzero coefficients extended by 1
outside the window. -/
theorem row_grid_ne (R : Ratio) (g : Frame U u) (ha : α ≠ 0)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((R.p:ℝ)/R.q)))
    (L M : ℕ) :
    ∃ c : ℕ → subK g E, (∀ j, c j ≠ 0) ∧ ∀ j < M,
      atom U α u (L+j) = (c j : H U E) * (scale U α u (R.q^(L+M)) ^ (R.p^L)) ^ tick R M j := by
  have aux (j : ℕ) : ∃ c : subK g E, c ≠ 0 ∧ (j < M →
      atom U α u (L+j) = (c : H U E) * (scale U α u (R.q^(L+M)) ^ (R.p^L)) ^ tick R M j) := by
    by_cases hj : j < M
    · obtain ⟨c,hc,hc0,he⟩ := grid_atom (A:=R.p) (b:=R.q) g ha R.hq hl
        (show L+j ≤ L+M by omega)
      refine ⟨⟨c,hc⟩, fun e => hc0 (congrArg (fun x : subK g E => (x : H U E)) e), ?_⟩
      intro _
      have hex : R.p^(L+j)*R.q^(L+M-(L+j)) = R.p^L * tick R M j := by
        rw [show L+M-(L+j) = M-j by omega, pow_add, Nat.mul_assoc, tick]
      rw [he, hex, pow_mul, mul_comm]
    · exact ⟨1, one_ne_zero, fun h => (hj h).elim⟩
  choose c hc0 hc using aux
  exact ⟨c,hc0,hc⟩

theorem row_grid (R : Ratio) (g : Frame U u) (ha : α ≠ 0)
    (hl : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((R.p:ℝ)/R.q)))
    (L M : ℕ) :
    ∃ c : ℕ → subK g E, ∀ j < M,
      atom U α u (L+j) = (c j : H U E) * (scale U α u (R.q^(L+M)) ^ (R.p^L)) ^ tick R M j := by
  obtain ⟨c,_,hc⟩ := row_grid_ne R g ha hl L M
  exact ⟨c,hc⟩

/-- The R.q^M-th power of the window parameter is already available at cut L. -/
theorem row_grid_mem (R : Ratio) (g : Frame U u) (ha : α ≠ 0) (L M : ℕ)
    (T : Subfield (H U E)) (hBT : subK g E ≤ T) (ht : scale U α u (R.q^L) ∈ T) :
    (scale U α u (R.q^(L+M)) ^ (R.p^L)) ^ (R.q^M) ∈ T := by
  obtain ⟨c,hc,hc0,he⟩ := grid_scale g ha (pow_pos R.qpos L)
    (pow_pos R.qpos M)
  rw [← pow_add] at he
  rw [he] at ht
  have hx : scale U α u (R.q^(L+M)) ^ (R.q^M) ∈ T := by
    simpa only [mul_div_cancel_right₀ _ hc0] using T.div_mem ht (hBT hc)
  rw [← pow_mul, Nat.mul_comm (R.p^L) (R.q^M), pow_mul]
  exact T.pow_mem hx _

end
end RowAI
