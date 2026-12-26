module
public import PolySeam.Base

@[expose] public section

/-! # Separation by the two leading terms of a seam position

For integer radix `b ≥ 2`, a positive degree and an arbitrary positive real
leading coefficient, the pair of asymptotic coefficients determines the
degree, the leading coefficient and the integer displacement. The proof
allows perfect-power radices. A norm argument gives the radical basis used
by the two projections.
-/

noncomputable section
namespace PolySeam

open Finset IntermediateField Polynomial

/-- The ratio of the second asymptotic coefficient to the first one. -/
def phase (b : ℝ) (d : ℕ) (k : ℤ) : ℝ :=
  ((k : ℝ) - 1 / (b ^ (1 / (d : ℝ)) - 1)) / d

/-- The coefficient of `N b^N` at width `d N + k`. -/
def lead (b : ℝ) (d : ℕ) (c : ℝ) (k : ℤ) : ℝ :=
  (d : ℝ) * (b ^ k / c) ^ (1 / (d : ℝ))

/-- The coefficient of `b^N` at width `d N + k`. -/
def second (b : ℝ) (d : ℕ) (c : ℝ) (k : ℤ) : ℝ :=
  lead b d c k * phase b d k

/-- If `x^m` is a natural number, the absolute norm of `x` is `x^r`
where `r` is the degree of `x`. This power is rational, hence integral. -/
private theorem radical_data {x : ℝ} {m b : ℕ} (hx : 1 < x) (hm : 0 < m)
    (hxm : x ^ m = b) :
    ∃ (r : ℕ) (A : ℤ), 0 < r ∧ 2 ≤ A ∧ x ^ r = A ∧
      LinearIndependent ℚ (fun i : Fin r => x ^ i.val) := by
  have hi : IsIntegral ℚ x := by
    refine ⟨X ^ m - C (b : ℚ), monic_X_pow_sub_C _ hm.ne', ?_⟩
    simp [hxm]
  let r := (minpoly ℚ x).natDegree
  have hr : 0 < r := minpoly.natDegree_pos hi
  let y := AdjoinSimple.gen ℚ x
  have hym : y ^ m = (b : ℚ⟮x⟯) := by
    apply Subtype.ext
    simpa [y, AdjoinSimple.gen] using hxm
  let q := Algebra.norm ℚ y
  have hq : q ^ m = (b : ℚ) ^ r := by
    unfold q r
    rw [← map_pow, hym, Algebra.norm_natCast, adjoin.finrank hi]
  have hxr : (x ^ r) ^ m = (b : ℝ) ^ r := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hxm]
  have he : x ^ r = ((|q| : ℚ) : ℝ) := by
    rw [Rat.cast_abs]
    apply (pow_left_inj₀ (pow_nonneg (by linarith : 0 ≤ x) r) (abs_nonneg _) hm.ne').mp
    rw [hxr, ← abs_pow, ← Rat.cast_pow, hq, Rat.cast_pow, Rat.cast_natCast,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (b : ℝ) ^ r)]
  have ha : ∃ a : ℤ, x ^ r = a := by
    by_contra h
    have hirr := irrational_nrt_of_notint_nrt m (↑(b ^ r : ℕ)) (by simpa using hxr) h hm
    exact hirr ⟨|q|, he.symm⟩
  obtain ⟨A, hA⟩ := ha
  have hA' : 1 < A := by
    have : (1 : ℝ) < A := hA ▸ one_lt_pow₀ hx hr.ne'
    exact_mod_cast this
  exact ⟨r, A, hr, by omega, hA, linearIndependent_pow (K := ℚ) x⟩

/-- Keep precisely the powers whose exponents are multiples of `g`. -/
private theorem radical_project {x : ℝ} {r g : ℕ} {A : ℤ} (hr : 0 < r)
    (hA : x ^ r = A) (hi : LinearIndependent ℚ (fun i : Fin r => x ^ i.val))
    (hg : g ∣ r) :
    ∃ F : ℝ →ₗ[ℚ] ℝ, ∀ n : ℕ, F (x ^ n) = if g ∣ n then x ^ n else 0 := by
  let B : Fin r → ℝ := fun i => x ^ i.val
  let C' : Fin r → ℝ := fun i => if g ∣ i.val then x ^ i.val else 0
  let L := Finsupp.linearCombination ℚ B
  obtain ⟨G, hG⟩ := L.exists_leftInverse_of_injective (linearIndependent_iff_ker.mp hi)
  let F := (Finsupp.linearCombination ℚ C').comp G
  have hF (i : Fin r) : F (B i) = C' i := by
    have h := DFunLike.congr_fun hG (Finsupp.single i 1)
    change G (Finsupp.linearCombination ℚ B (Finsupp.single i 1)) = Finsupp.single i 1 at h
    rw [Finsupp.linearCombination_single, one_smul] at h
    rw [show F (B i) = Finsupp.linearCombination ℚ C' (G (B i)) by rfl,
      h, Finsupp.linearCombination_single, one_smul]
  refine ⟨F, fun n => ?_⟩
  have hs : F (x ^ (n % r)) = if g ∣ n % r then x ^ (n % r) else 0 :=
    hF ⟨n % r, Nat.mod_lt n hr⟩
  have he : x ^ n = (A ^ (n / r) : ℤ) • (x ^ (n % r)) := by
    rw [zsmul_eq_mul, Int.cast_pow, ← hA, ← pow_mul, ← pow_add, add_comm, Nat.mod_add_div]
  rw [he, map_zsmul, hs]
  simp only [Nat.dvd_mod_iff hg]
  split <;> simp

private def rate (x : ℝ) (n : ℕ) : ℝ := n / (x ^ n - 1)

/-- Rewrite the denominator by a finite geometric progression. -/
private theorem rate_geom {x : ℝ} {r n : ℕ} {A : ℤ} (hx : 1 < x)
    (hr : 0 < r) (hn : 0 < n) (hA : x ^ r = A) :
    rate x n = ((n : ℚ) / ((A : ℚ) ^ n - 1)) • ∑ j ∈ range r, x ^ (n * j) := by
  have ha : 1 < (A : ℝ) := hA ▸ one_lt_pow₀ hx hr.ne'
  have h1 := sub_pos.mpr (one_lt_pow₀ hx hn.ne')
  have h2 := sub_pos.mpr (one_lt_pow₀ ha hn.ne')
  have he : (∑ j ∈ range r, x ^ (n * j)) * (x ^ n - 1) = (A : ℝ) ^ n - 1 := by
    simp_rw [pow_mul]
    rw [geom_sum_mul, ← pow_mul, Nat.mul_comm, pow_mul, hA]
  rw [rate, Rat.smul_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_sub,
    Rat.cast_pow, Rat.cast_intCast, Rat.cast_one, div_eq_iff h1.ne', mul_assoc, he,
    div_mul_cancel₀ _ h2.ne']

private theorem projected_rate_fixed_iff {x : ℝ} {r n g : ℕ} {A : ℤ}
    {F : ℝ →ₗ[ℚ] ℝ} (hx : 1 < x) (hr : 0 < r) (hn : 0 < n) (hg : g ∣ r)
    (hA : x ^ r = A) (hF : ∀ t : ℕ, F (x ^ t) = if g ∣ t then x ^ t else 0) :
    F (rate x n) = rate x n ↔ g ∣ n := by
  have ha : 1 < (A : ℝ) := hA ▸ one_lt_pow₀ hx hr.ne'
  rw [rate_geom hx hr hn hA, map_smul, map_sum]
  constructor
  · intro h
    by_contra hgn
    have hr' : 1 < r := by
      by_contra! hr'
      have hg1 : g = 1 := Nat.dvd_one.mp ((show r = 1 by omega) ▸ hg)
      exact hgn (hg1 ▸ one_dvd n)
    have hsum : (∑ j ∈ range r, F (x ^ (n * j))) < ∑ j ∈ range r, x ^ (n * j) := by
      apply Finset.sum_lt_sum
      · intro j _
        rw [hF]
        split
        · exact le_rfl
        · exact pow_nonneg (by linarith) _
      · refine ⟨1, mem_range.mpr hr', ?_⟩
        rw [Nat.mul_one, hF, ite_eq_right hgn]
        exact pow_pos (by linarith) _
    have hpos : 0 < (n : ℝ) / ((A : ℝ) ^ n - 1) :=
      div_pos (by positivity) (sub_pos.mpr (one_lt_pow₀ ha hn.ne'))
    simp only [Rat.smul_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_sub,
      Rat.cast_pow, Rat.cast_intCast, Rat.cast_one] at h
    exact (mul_lt_mul_of_pos_left hsum hpos).ne h
  · intro hgn
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hF, ite_eq_left (dvd_mul_of_dvd_left hgn j)]

private theorem projected_rate_coprime {x : ℝ} {r n : ℕ} {A : ℤ}
    {F : ℝ →ₗ[ℚ] ℝ} (hx : 1 < x) (hr : 0 < r) (hn : 0 < n)
    (hA : x ^ r = A) (hF : ∀ t : ℕ, F (x ^ t) = if r ∣ t then x ^ t else 0)
    (hcop : Nat.Coprime r n) : F (rate x n) = rate A n := by
  rw [rate_geom hx hr hn hA, map_smul, map_sum, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr hr)]
  · rw [hF]
    simp [Rat.smul_def, rate]
  · intro j hj hj0
    have hnj : ¬ r ∣ n * j := fun h =>
      (mem_range.mp hj).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0)
        (hcop.dvd_of_dvd_mul_left h))
    rw [hF, ite_eq_right hnj]

private theorem coprime_of_rate_diff {x : ℝ} {r u v : ℕ} {A z : ℤ}
    (hx : 1 < x) (hr : 0 < r) (hu : 0 < u) (hv : 0 < v)
    (hA : x ^ r = A) (hi : LinearIndependent ℚ (fun i : Fin r => x ^ i.val))
    (hc : Nat.Coprime u v) (hz : rate x u - rate x v = z) :
    Nat.Coprime r u := by
  have hg := Nat.gcd_dvd_left r u
  obtain ⟨F, hF⟩ := radical_project hr hA hi hg
  have hF1 : F 1 = 1 := by simpa using hF 0
  have hFz : F z = z := by simpa [zsmul_eq_mul, hF1] using map_zsmul F z (1 : ℝ)
  have hu' := (projected_rate_fixed_iff hx hr hu hg hA hF).mpr (Nat.gcd_dvd_right r u)
  have h := congrArg F hz
  rw [map_sub, hu', hFz] at h
  have hv' := (projected_rate_fixed_iff hx hr hv hg hA hF).mp (by linarith)
  have hdiv := Nat.dvd_gcd (Nat.gcd_dvd_right r u) hv'
  rw [hc.gcd_eq_one] at hdiv
  exact Nat.dvd_one.mp hdiv

private theorem rate_succ_lt {x : ℝ} {n : ℕ} (hx : 1 < x) (hn : 0 < n) :
    rate x (n + 1) < rate x n := by
  have hs : (∑ j ∈ range n, x ^ j) < ∑ _j ∈ range n, x ^ n := by
    apply Finset.sum_lt_sum
    · exact fun j hj => (pow_lt_pow_right₀ hx (mem_range.mp hj)).le
    · exact ⟨0, mem_range.mpr hn, pow_lt_pow_right₀ hx hn⟩
  have h := mul_lt_mul_of_pos_right hs (sub_pos.mpr hx)
  rw [geom_sum_mul, sum_const, card_range, nsmul_eq_mul] at h
  unfold rate
  rw [div_lt_div_iff₀ (sub_pos.mpr (one_lt_pow₀ hx (Nat.succ_ne_zero n)))
    (sub_pos.mpr (one_lt_pow₀ hx hn.ne')), Nat.cast_add, Nat.cast_one, pow_succ]
  linarith

private theorem rate_bounds {x : ℝ} {n : ℕ} (hx : 2 ≤ x) (hn : 0 < n) :
    0 < rate x n ∧ rate x n ≤ 1 := by
  have hx1 : 1 < x := by linarith
  refine ⟨div_pos (by positivity) (sub_pos.mpr (one_lt_pow₀ hx1 hn.ne')), ?_⟩
  have hmono : StrictAnti (fun j : ℕ => rate x (j + 1)) :=
    strictAnti_nat_of_succ_lt (fun j => rate_succ_lt hx1 (Nat.succ_pos j))
  have h := hmono.antitone (Nat.zero_le (n - 1))
  simp only [Nat.sub_add_cancel hn, zero_add] at h
  apply h.trans
  rw [rate, Nat.cast_one, pow_one, div_le_one (sub_pos.mpr hx1)]
  linarith

/-- An integral difference between the two reciprocal slopes is impossible
for distinct coprime exponents, even for a perfect-power radix. -/
private theorem rate_diff_integral {x : ℝ} {r u v : ℕ} {A z : ℤ}
    (hx : 1 < x) (hr : 0 < r) (hu : 0 < u) (hv : 0 < v)
    (hA : x ^ r = A) (ha : 2 ≤ A) (hi : LinearIndependent ℚ (fun i : Fin r => x ^ i.val))
    (hc : Nat.Coprime u v) (hz : rate x u - rate x v = z) :
    u = v := by
  have hcu := coprime_of_rate_diff hx hr hu hv hA hi hc hz
  have hcv := coprime_of_rate_diff (z := -z) hx hr hv hu hA hi hc.symm
    (by rw [Int.cast_neg]; linarith)
  obtain ⟨F, hF⟩ := radical_project hr hA hi (dvd_refl r)
  have hF1 : F 1 = 1 := by simpa using hF 0
  have hFz : F z = z := by simpa [zsmul_eq_mul, hF1] using map_zsmul F z (1 : ℝ)
  have h := congrArg F hz
  rw [map_sub, projected_rate_coprime hx hr hu hA hF hcu,
    projected_rate_coprime hx hr hv hA hF hcv, hFz] at h
  have h2 : 2 ≤ (A : ℝ) := by exact_mod_cast ha
  obtain ⟨hup, hu1⟩ := rate_bounds h2 hu
  obtain ⟨hvp, hv1⟩ := rate_bounds h2 hv
  have hz1 : -1 < z := by exact_mod_cast (show (-1 : ℝ) < z by linarith)
  have hz2 : z < 1 := by exact_mod_cast (show (z : ℝ) < 1 by linarith)
  have hz0 : z = 0 := by omega
  rw [hz0, Int.cast_zero, sub_eq_zero] at h
  have hmono : StrictAnti (fun j : ℕ => rate A (j + 1)) :=
    strictAnti_nat_of_succ_lt (fun j => rate_succ_lt (by linarith) (Nat.succ_pos j))
  have he : u - 1 = v - 1 :=
    hmono.injective (by simpa only [Nat.sub_add_cancel hu, Nat.sub_add_cancel hv] using h)
  omega

private theorem mul_phase {b : ℝ} {d m u : ℕ} (hb : 0 < b)
    (hd : 0 < d) (hu : 0 < u) (hm : m = d * u) (k : ℤ) :
    (m : ℝ) * phase b d k =
      (u : ℝ) * k - rate (b ^ (1 / (m : ℝ))) u := by
  have he : (b ^ (1 / (m : ℝ))) ^ u = b ^ (1 / (d : ℝ)) := by
    rw [← Real.rpow_mul_natCast hb.le]
    congr 1
    rw [hm, Nat.cast_mul]
    field_simp
  rw [phase, rate, he, hm, Nat.cast_mul]
  rw [mul_comm (d : ℝ), mul_assoc, mul_div_cancel₀ _ (by positivity : (d : ℝ) ≠ 0)]
  ring

/-- Equality of normalized second coefficients forces the same degree and
the same displacement. There is no restriction on the prime factors of `b`. -/
theorem phase_injective {b d e : ℕ} {k l : ℤ} (hb : 2 ≤ b) (hd : 0 < d) (he : 0 < e)
    (h : phase b d k = phase b e l) : d = e ∧ k = l := by
  let g := Nat.gcd d e
  let u := e / g
  let v := d / g
  let m := d * u
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd he (Nat.gcd_dvd_right d e)) hg
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d e)) hg
  have hcop : Nat.Coprime u v := (Nat.coprime_div_gcd_div_gcd hg).symm
  have hug : u * g = e := Nat.div_mul_cancel (Nat.gcd_dvd_right d e)
  have hvg : v * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d e)
  have hm : 0 < m := Nat.mul_pos hd hu
  have hme : m = e * v := by
    calc
      m = (v * g) * u := by rw [hvg]
      _ = (u * g) * v := by ring
      _ = e * v := by rw [hug]
  let x : ℝ := (b : ℝ) ^ (1 / (m : ℝ))
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hbp : (0 : ℝ) < b := by linarith
  have hx : 1 < x := Real.one_lt_rpow hb1 (by positivity)
  have hxm : x ^ m = b := by
    rw [show x = (b : ℝ) ^ (1 / (m : ℝ)) by rfl, one_div,
        Real.rpow_inv_natCast_pow hbp.le hm.ne']
  obtain ⟨r, A, hr, ha, hA, hi⟩ := radical_data hx hm hxm
  have hz : rate x u - rate x v = (((u : ℤ) * k - (v : ℤ) * l : ℤ) : ℝ) := by
    have h' := congrArg (fun a : ℝ => m * a) h
    change (m : ℝ) * phase b d k = (m : ℝ) * phase b e l at h'
    rw [mul_phase hbp hd hu (rfl : m = d * u), mul_phase hbp he hv hme] at h'
    push_cast
    unfold x
    linarith
  have huv := rate_diff_integral hx hr hu hv hA ha hi hcop hz
  have hde : d = e := by rw [← hvg, ← hug, huv]
  rw [hde, phase, phase, div_left_inj₀ (by positivity : (e : ℝ) ≠ 0), sub_left_inj] at h
  exact ⟨hde, Int.cast_injective h⟩

theorem lead_pos {b c : ℝ} {d : ℕ} (hb : 0 < b) (hd : 0 < d) (hc : 0 < c)
    (k : ℤ) : 0 < lead b d c k := by
  unfold lead
  positivity

/-- Two-term separation for every common integer radix at least two.
The coefficient may be any strictly positive real number. -/
theorem labels_injective {b d e : ℕ} {c f : ℝ} {k l : ℤ} (hb : 2 ≤ b)
    (hd : 0 < d) (he : 0 < e) (hc : 0 < c) (hf : 0 < f)
    (h₁ : lead b d c k = lead b e f l) (h₂ : second b d c k = second b e f l) :
    d = e ∧ c = f ∧ k = l := by
  have hbp : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  rw [second, second, ← h₁] at h₂
  obtain ⟨rfl, rfl⟩ := phase_injective hb hd he
    (mul_left_cancel₀ (lead_pos hbp hd hc k).ne' h₂)
  have hbk : 0 < (b : ℝ) ^ k := by positivity
  unfold lead at h₁
  have heq := congrArg (fun a : ℝ => a ^ d)
    (mul_left_cancel₀ (by positivity : (d : ℝ) ≠ 0) h₁)
  rw [one_div, Real.rpow_inv_natCast_pow (div_pos hbk hc).le hd.ne',
    Real.rpow_inv_natCast_pow (div_pos hbk hf).le hd.ne',
    div_eq_div_iff hc.ne' hf.ne'] at heq
  exact ⟨rfl, (mul_left_cancel₀ hbk.ne' heq).symm, rfl⟩

/-- One variable contributes at most one label at any given leading weight. -/
theorem lead_strictMono {b c : ℝ} {d : ℕ} (hb : 1 < b) (hd : 0 < d) (hc : 0 < c) :
    StrictMono (lead b d c) := by
  intro k l hkl
  have hb' : 0 < b := zero_lt_one.trans hb
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity)
    (div_lt_div_of_pos_right (zpow_lt_zpow_right₀ hb hkl) hc)
    (by positivity : (0 : ℝ) < 1 / d)) (Nat.cast_pos.mpr hd)

/-- Express the first term using the positive real roots in the calendar. -/
theorem lead_eq_roots {b c α s : ℝ} {d : ℕ} (hd : 0 < d)
    (hα : 0 < α) (hs : 0 < s) (hαd : α ^ d = 1 / c) (hsd : s ^ d = b)
    (k : ℤ) : lead b d c k = d * (α * s ^ k) := by
  have ht : (α * s ^ k) ^ d = b ^ k / c := by
    rw [mul_pow, hαd, ← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast, hsd]
    ring
  rw [lead, ← ht, one_div, Real.pow_rpow_inv_natCast (by positivity) hd.ne']

/-- Express the second term using the positive real roots in the calendar. -/
theorem second_eq_roots {b c α s : ℝ} {d : ℕ} (hd : 0 < d)
    (hα : 0 < α) (hs : 0 < s) (hαd : α ^ d = 1 / c) (hsd : s ^ d = b)
    (k : ℤ) : second b d c k = ((k : ℝ) - 1 / (s - 1)) * (α * s ^ k) := by
  have h : b ^ (1 / (d : ℝ)) = s := by
    rw [← hsd, one_div, Real.pow_rpow_inv_natCast hs.le hd.ne']
  rw [second, phase, lead_eq_roots hd hα hs hαd hsd, h]
  field_simp

/-- Translating a displacement by a multiple of its degree rescales the weight. -/
theorem lead_shift {b c : ℝ} {d : ℕ} (hb : 0 < b) (hd : 0 < d) (hc : 0 < c)
    (k t : ℤ) : lead b d c (k + d * t) = b ^ t * lead b d c k := by
  have ht : b ^ (k + (d : ℤ) * t) / c = (b ^ t) ^ d * (b ^ k / c) := by
    rw [zpow_add₀ hb.ne', mul_comm (d : ℤ) t, zpow_mul, zpow_natCast]
    ring
  rw [lead, ht, Real.mul_rpow (by positivity) (by positivity), lead, one_div,
    Real.pow_rpow_inv_natCast (by positivity) hd.ne']
  ring

/-- The normalized second coefficient changes by an integer under translation. -/
theorem phase_shift (b : ℝ) {d : ℕ} (hd : 0 < d) (k t : ℤ) :
    phase b d (k + d * t) = phase b d k + t := by
  unfold phase
  push_cast
  field_simp
  ring

/-- The translation formula for the second coefficient. -/
theorem second_shift {b c : ℝ} {d : ℕ} (hb : 0 < b) (hd : 0 < d) (hc : 0 < c)
    (k t : ℤ) : second b d c (k + d * t) =
      b ^ t * (second b d c k + t * lead b d c k) := by
  rw [second, lead_shift hb hd hc, phase_shift b hd, second]
  ring

end PolySeam
end
