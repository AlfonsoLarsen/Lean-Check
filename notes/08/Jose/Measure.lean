module
public import Jose.Limit
public import Jose.Witness
public import Jose.Cost
public import Jose.Gap
public import Jose.Clear
public import Jose.Rich
public import Jose.ExtendSparse
public import Jose.Scale

@[expose] public section

/-! A polynomial lower bound uniform in the coefficients, followed by
denominator clearing and removal of the finiteness hypotheses. -/
noncomputable section
namespace Jose
open Filter Topology MvPolynomial

theorem integer_bound {ι σ : Type} [Fintype ι] [Fintype σ]
    (a : ι → ℕ → ℕ) (A : ι × ℕ → σ → ℤ) (b : σ → ℤ) (B : ℕ) (hB : 2 ≤ B)
    (hs : Sparse a) (hr : Rich a) (M : ℕ) (h : Directions A M)
    (hsum : ∀ (q : ℝ), 0 < q → q < 1 → ∀ j, Summable
      (fun v : ι × ℕ => |(A v j : ℝ)| * q ^ (a v.1 v.2))) :
    Bound (values a A b (1/(B:ℝ))) := by
  classical
  intro F
  obtain ⟨K, hK⟩ := uniform_witness a A b hs hr M h F
  obtain ⟨N₀,hN⟩ := eventually_atTop.mp hK
  obtain ⟨L,hL⟩ := cost a A b B K N₀ hB hsum F
  refine ⟨L, fun H P hF hH hP => ?_⟩
  obtain ⟨n,q,hn,h0,hq,hq1,hqpow,hL',hcost⟩ := hL H
  obtain ⟨w,hcard,hw,hpr,hc⟩ := hN (2*n) h0 P hF hP
  have hb : (1:ℝ) < B := by exact_mod_cast hB
  have hx : 0 < 1 / (B:ℝ) := by positivity
  have hx1 : 1/(B:ℝ) < 1 := div_lt_self zero_lt_one hb
  refine hL'.trans (ge_of_tendsto
    (finite_limit a A b _ hx (hsum _ hx hx1) P).abs ?_)
  filter_upwards [eventually_ge_atTop w.toFinset] with S hS
  exact finite_gap a B K n hB hn q hq hq1 hqpow (subPoly A b S P) w hw hpr
    ((degree_sub A b S P).trans hcard.ge) (hc S hS) (hcost P hF hH S)

/-- Distinct degrees are required only within a single group. -/
theorem finite_ratio_bound {ι σ : Type} [Fintype ι] [Fintype σ]
    (a : ι → ℕ → ℕ) (r : ι → ℝ) (ha : ∀ i, StrictMono (a i)) (hr : ∀ i, 1 < r i)
    (ht : ∀ i, Tendsto (fun k => (a i (k+1) : ℝ) / a i k) atTop (𝓝 (r i)))
    (hi : ∀ i j, i ≠ j → ∀ k l : ℕ, 0 < k → 0 < l → r i ^ k ≠ r j ^ l)
    (g : σ → ι) (W : σ → Polynomial ℚ) (c : σ → ℚ)
    (hw : ∀ j, W j ≠ 0)
    (hd : ∀ j l, g j = g l → (W j).natDegree = (W l).natDegree → j = l)
    (B : ℕ) (hB : 2 ≤ B) :
    Bound (fun j => (c j : ℝ) + ∑' k, (↑((W j).eval (a (g j) k : ℚ) : ℚ) : ℝ) *
      (1/(B:ℝ)) ^ (a (g j) k)) := by
  classical
  have hb : (1:ℝ) < B := by exact_mod_cast hB
  have hx : 0 < 1 / (B:ℝ) := by positivity
  have hx1 : 1/(B:ℝ) < 1 := div_lt_self zero_lt_one hb
  obtain ⟨A,b,z,hz,hA,hsum,hval⟩ := clear_weights a ha g W c _ hx hx1
  obtain ⟨M,hM⟩ := direction_step a A ha g W (fun j => (z j : ℚ))
    (fun j => by exact_mod_cast hz j) hw hd hA
  apply bound_scale _ z hz
  simp_rw [← hval]
  exact integer_bound a A b B hB (sparse_of_ratios a r ha hr ht)
    (rich_of_ratios a r ha hr ht hi) M hM hsum

/-- No assumption on the speed of convergence of the ratios. -/
theorem ratio_bound {ι σ : Type}
    (a : ι → ℕ → ℕ) (r : ι → ℝ) (ha : ∀ i, StrictMono (a i)) (hr : ∀ i, 1 < r i)
    (ht : ∀ i, Tendsto (fun k => (a i (k+1) : ℝ) / a i k) atTop (𝓝 (r i)))
    (hi : ∀ i j, i ≠ j → ∀ k l : ℕ, 0 < k → 0 < l → r i ^ k ≠ r j ^ l)
    (g : σ → ι) (W : σ → Polynomial ℚ) (c : σ → ℚ)
    (hw : ∀ j, W j ≠ 0)
    (hd : ∀ j l, g j = g l → (W j).natDegree = (W l).natDegree → j = l)
    (B : ℕ) (hB : 2 ≤ B) :
    Bound (fun j => (c j : ℝ) + ∑' k, (↑((W j).eval (a (g j) k : ℚ) : ℚ) : ℝ) *
      (1/(B:ℝ)) ^ (a (g j) k)) := by
  classical
  apply bound_of_finite
  intro s
  let t := s.image g
  let f : s → t := fun j => ⟨g j, Finset.mem_image_of_mem g j.property⟩
  exact finite_ratio_bound (fun i : t => a i) (fun i : t => r i)
    (fun i => ha i) (fun i => hr i) (fun i => ht i)
    (fun i j h => hi i j (fun he => h (Subtype.ext he))) f
    (fun j => W j) (fun j => c j) (fun j => hw j)
    (fun j l h1 h2 => Subtype.ext (hd j l (congrArg Subtype.val h1) h2)) B hB

end Jose
