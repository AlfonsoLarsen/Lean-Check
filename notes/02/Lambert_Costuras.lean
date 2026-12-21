import Mathlib

-- Kepler/Kernel.lean
section ArchivoKeplerKernel

/-! # El sistema lineal para el auxiliar de Fibonacci -/


namespace Kepler.Fib

/-- Las primeras `D^2 * B` condiciones lineales dejan un núcleo no trivial
entre los coeficientes de grados `i < D * B` y `j ≤ D` sobre cualquier cuerpo. -/
theorem jet_kernel {K : Type*} [Field K] {D B : ℕ} (hD : 0 < D) (hB : 0 < B)
    (M : Fin (D ^ 2 * B) → Fin (D * B) → Fin (D + 1) → K) :
    ∃ P : Fin (D * B) → Fin (D + 1) → K, P ≠ 0 ∧
      ∀ r, (∑ i, ∑ j, P i j * M r i j) = 0 := by
  let L : (Fin (D * B) → Fin (D + 1) → K) →ₗ[K] (Fin (D ^ 2 * B) → K) :=
    { toFun := fun P r ↦ ∑ i, ∑ j, P i j * M r i j
      map_add' := by
        intro P R
        funext r
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro c P
        funext r
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  have hdim : Module.finrank K (Fin (D ^ 2 * B) → K) <
      Module.finrank K (Fin (D * B) → Fin (D + 1) → K) := by
    rw [Module.finrank_fin_fun, Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    rw [pow_two, mul_assoc D D B, mul_comm D (D * B)]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self D) (Nat.mul_pos hD hB)
  obtain ⟨P, hP, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hdim)
  exact ⟨P, hne, fun r ↦ congrFun (LinearMap.mem_ker.mp hP) r⟩

end Kepler.Fib

end ArchivoKeplerKernel

-- Kepler/SimpleJet.lean
section ArchivoKeplerSimpleJet

/-! # Un auxiliar cuyo jet derivado es no nulo -/


namespace Kepler.Fib

/-- Coeficientes de la derivada respecto de Y en el mismo rectángulo.
La columna de grado D queda en cero. -/
def dy {K : Type*} [Field K] {D B : ℕ} (P : Fin (D * B) → Fin (D + 1) → K) :
    Fin (D * B) → Fin (D + 1) → K :=
  fun i j ↦ if h : j.val + 1 < D + 1 then
    ((j.val + 1 : ℕ) : K) * P i ⟨j.val + 1, h⟩ else 0

/-- En característica cero, un auxiliar del núcleo sin dependencia efectiva
en Y es nulo. La columna constante se recupera en las primeras D * B filas. -/
theorem zero_of_dy_eq_zero {K : Type*} [Field K] [CharZero K] {D B : ℕ}
    (hD : 0 < D) (M : Fin (D ^ 2 * B) → Fin (D * B) → Fin (D + 1) → K)
    (hM : ∀ r i, M r i 0 = if r.val = i.val then 1 else 0)
    (P : Fin (D * B) → Fin (D + 1) → K)
    (hP : ∀ r, (∑ i, ∑ j, P i j * M r i j) = 0)
    (hd : dy (D := D) (B := B) P = 0) : P = 0 := by
  have hpos (i : Fin (D * B)) (j : Fin (D + 1)) (hj : j ≠ 0) : P i j = 0 := by
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    have h := congrFun (congrFun hd i) k.castSucc
    have hk : k.castSucc.val + 1 < D + 1 := k.succ.isLt
    rw [dy, dite_eq_left hk] at h
    change ((k.val + 1 : ℕ) : K) * P i k.succ = 0 at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k.val))
  have hsize : D * B ≤ D ^ 2 * B := by
    rw [pow_two]
    exact Nat.mul_le_mul_right B (Nat.le_mul_of_pos_left D hD)
  funext i j
  by_cases hj : j = 0
  · subst j
    let r : Fin (D ^ 2 * B) := ⟨i.val, i.isLt.trans_le hsize⟩
    have hrow (l : Fin (D * B)) : (∑ k, P l k * M r l k) = P l 0 * M r l 0 := by
      apply Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)
      intro k _ hk
      rw [hpos l k hk, zero_mul]
    have h := hP r
    simp only [hrow, hM] at h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at h
    · simpa [r] using h
    · intro l _ hl
      rw [ite_eq_right (show r.val ≠ l.val from fun he ↦ hl (Fin.ext he.symm)), mul_zero]
  · exact hpos i j hj

/-- Con la columna constante normalizada, se puede anular el jet del
auxiliar sin anular simultáneamente el de su derivada respecto de Y. -/
theorem simple_jet {K : Type*} [Field K] [CharZero K] {D B : ℕ}
    (hD : 0 < D) (hB : 0 < B)
    (M : Fin (D ^ 2 * B) → Fin (D * B) → Fin (D + 1) → K)
    (hM : ∀ r i, M r i 0 = if r.val = i.val then 1 else 0) :
    ∃ P : Fin (D * B) → Fin (D + 1) → K, P ≠ 0 ∧
      (∀ r, (∑ i, ∑ j, P i j * M r i j) = 0) ∧
      ∃ r, (∑ i, ∑ j, dy (D := D) (B := B) P i j * M r i j) ≠ 0 := by
  by_contra hbad
  -- Si la derivación preservara el núcleo, el descenso en la cota del
  -- grado obligaría a que todos los auxiliares del núcleo fueran cero.
  have kill : ∀ n : ℕ, ∀ P : Fin (D * B) → Fin (D + 1) → K,
      (∀ r, (∑ i, ∑ j, P i j * M r i j) = 0) →
      (∀ i j, n ≤ j.val → P i j = 0) → P = 0 := by
    intro n
    induction n with
    | zero =>
      intro P _ hdeg
      exact funext fun i ↦ funext fun j ↦ hdeg i j (Nat.zero_le _)
    | succ n ih =>
      intro P hP hdeg
      by_cases hz : P = 0
      · exact hz
      apply zero_of_dy_eq_zero hD M hM P hP
      apply ih
      · intro r
        by_contra h
        exact hbad ⟨P, hz, hP, r, h⟩
      · intro i j hj
        unfold dy
        split
        · rw [hdeg i _ (Nat.succ_le_succ hj), mul_zero]
        · rfl
  obtain ⟨P, hne, hP⟩ := jet_kernel hD hB M
  exact hne (kill (D + 1) P hP fun _ j hj ↦ (Nat.not_le_of_lt j.isLt hj).elim)

end Kepler.Fib

end ArchivoKeplerSimpleJet

-- Kepler/Clear.lean
section ArchivoKeplerClear

/-! Limpieza de denominadores constantes en una familia finita. -/


namespace Kepler.Fib

open Finset

/-- Evaluation on a finite rectangular array of coefficients. -/
def evalAux {K : Type} [Field K] {m n : ℕ} (P : Fin m → Fin n → K) (x y : K) : K :=
  ∑ i, ∑ j, P i j * x ^ i.val * y ^ j.val

variable {K : Type} [Field K]

/-- A single positive natural number clears every coefficient of a finite family. -/
theorem clear_finite [NumberField K] {ι : Type} [Finite ι] (f : ι → K) :
    ∃ a : ℕ, 0 < a ∧ ∀ i, IsIntegral ℤ ((a : K) * f i) := by
  let _ := Fintype.ofFinite ι
  let d : ι → ℕ := fun i => Algebra.natDenominator (f i)
  refine ⟨∏ i, d i, ?_, ?_⟩
  · apply Finset.prod_pos
    intro i _
    have hi : IsAlgebraic ℤ (f i) :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ _).mpr (.of_finite ℚ (f i))
    exact Nat.pos_of_ne_zero hi.natDenominator_ne_zero
  · intro i
    rw [← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff]
    exact Finset.dvd_prod_of_mem d (mem_univ i)

/-- A denominator for the coefficients, multiplied by the denominator of the
second argument to the degree bound, clears the value at an integral first argument. -/
theorem clear_eval {m D : ℕ} (P : Fin m → Fin (D + 1) → K) {a d : ℕ} {x y : K}
    (ha : ∀ i j, IsIntegral ℤ ((a : K) * P i j)) (hx : IsIntegral ℤ x)
    (hy : IsIntegral ℤ ((d : K) * y)) :
    IsIntegral ℤ ((a : K) * (d : K) ^ D * evalAux P x y) := by
  unfold evalAux
  simp only [Finset.mul_sum]
  refine IsIntegral.sum _ fun i _ => IsIntegral.sum _ fun j _ => ?_
  have hj : j.val ≤ D := Nat.le_of_lt_succ j.isLt
  have hd : IsIntegral ℤ (d : K) := isIntegral_natCast d
  have heq : (a : K) * (d : K) ^ D * (P i j * x ^ i.val * y ^ j.val) =
      ((a : K) * P i j) * x ^ i.val * ((d : K) * y) ^ j.val * (d : K) ^ (D - j.val) := by
    have hpow : (d : K) ^ D = (d : K) ^ j.val * (d : K) ^ (D - j.val) := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    rw [mul_pow, hpow]
    ring
  rw [heq]
  exact (((ha i j).mul (hx.pow i.val)).mul (hy.pow j.val)).mul (hd.pow (D - j.val))

end Kepler.Fib

end ArchivoKeplerClear

-- Kepler/Jet.lean
section ArchivoKeplerJet

/-! # Sustitución polinómica y anulación de los primeros coeficientes -/


namespace Kepler.Fib

open Polynomial

/-- Sustitución de Y por el polinomio f(X) en el auxiliar rectangular. -/
noncomputable def composed {K : Type} [Field K] {m n : ℕ}
    (P : Fin m → Fin n → K) (f : Polynomial K) : Polynomial K :=
  ∑ i, ∑ j, C (P i j) * X ^ i.val * f ^ j.val

/-- La evaluación de la composición coincide con la evaluación bivariada. -/
theorem eval_composed {K : Type} [Field K] {m n : ℕ}
    (P : Fin m → Fin n → K) (f : Polynomial K) (x : K) :
    eval x (composed P f) = evalAux P x (eval x f) := by
  simp only [composed, evalAux, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]

/-- Cada coeficiente de la composición es una forma lineal en P. -/
theorem coeff_composed {K : Type} [Field K] {m n : ℕ}
    (P : Fin m → Fin n → K) (f : Polynomial K) (r : ℕ) :
    (composed P f).coeff r = ∑ i, ∑ j, P i j * (X ^ i.val * f ^ j.val).coeff r := by
  simp only [composed, finsetSum_coeff, mul_assoc, coeff_C_mul]

/-- Los primeros D²B coeficientes se pueden anular simultáneamente dejando
al menos un coeficiente no nulo de la derivada en el mismo intervalo. -/
theorem jet_exists {K : Type} [Field K] [CharZero K] {D B : ℕ}
    (hD : 0 < D) (hB : 0 < B) (f : Polynomial K) :
    ∃ P : Fin (D * B) → Fin (D + 1) → K,
      (∀ r : ℕ, r < D ^ 2 * B → (composed P f).coeff r = 0) ∧
      ∃ r : ℕ, r < D ^ 2 * B ∧
        (composed (dy (D := D) (B := B) P) f).coeff r ≠ 0 := by
  let M (r : Fin (D ^ 2 * B)) (i : Fin (D * B)) (j : Fin (D + 1)) : K :=
    (X ^ i.val * f ^ j.val).coeff r.val
  have hM (r : Fin (D ^ 2 * B)) (i : Fin (D * B)) :
      M r i 0 = if r.val = i.val then 1 else 0 := by
    simp only [M, Fin.val_zero, pow_zero, mul_one, coeff_X_pow]
  obtain ⟨P, _, hP, r, hr⟩ := simple_jet hD hB M hM
  refine ⟨P, ?_, r.val, r.isLt, ?_⟩
  · intro s hs
    rw [coeff_composed]
    exact hP ⟨s, hs⟩
  · rw [coeff_composed]
    exact hr

end Kepler.Fib

end ArchivoKeplerJet

-- Kepler/Taylor.lean
section ArchivoKeplerTaylor

/-! # Resto polinómico continuo para la expansión en la segunda variable -/


namespace Kepler.Fib

noncomputable section

def powRest : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | j + 1, y, z => y * powRest j y z + (j : ℝ) * z ^ (j - 1)

lemma powRest_continuous (j : ℕ) :
    Continuous (fun p : ℝ × ℝ × ℝ => powRest j p.2.1 p.2.2) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    exact (continuous_snd.fst.mul ih).add
      (continuous_const.mul (continuous_snd.snd.pow _))

lemma taylor_pow (j : ℕ) (y z : ℝ) :
    y ^ j = z ^ j + (y - z) * ((j : ℝ) * z ^ (j - 1)) +
      (y - z) ^ 2 * powRest j y z := by
  induction j with
  | zero => simp [powRest]
  | succ j ih =>
    rw [pow_succ y, ih, powRest, Nat.cast_succ, Nat.add_sub_cancel]
    cases j with
    | zero => simp; ring
    | succ j =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring

lemma eval_dy_eq {K : Type} [Field K] {D B : ℕ}
    (P : Fin (D * B) → Fin (D + 1) → K) (x z : K) :
    evalAux (dy (D := D) (B := B) P) x z =
      ∑ i, ∑ j, P i j * x ^ i.val * ((j.val : K) * z ^ (j.val - 1)) := by
  unfold evalAux
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlast : dy (D := D) (B := B) P i (Fin.last D) = 0 := by simp [dy]
  rw [Fin.sum_univ_castSucc, hlast, zero_mul, zero_mul, add_zero]
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.castSucc.val + 1 < D + 1 := j.succ.isLt
  rw [dy, dite_eq_left hj]
  change ((j.val + 1 : ℕ) : K) * P i j.succ * x ^ i.val * z ^ j.val =
    P i j.succ * x ^ i.val * (((j.val + 1 : ℕ) : K) * z ^ j.val)
  ring

/-- Identidad exacta de Taylor, con un resto continuo incluso en la diagonal. -/
theorem taylor_aux {K : Subfield ℝ} {D B : ℕ}
    (P : Fin (D * B) → Fin (D + 1) → K) :
    ∃ R : ℝ → ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ × ℝ => R p.1 p.2.1 p.2.2) ∧
      ∀ x y z : K, (evalAux (K := ↥K) P x y : ℝ) = (evalAux (K := ↥K) P x z : ℝ) +
        ((y : ℝ) - (z : ℝ)) * (evalAux (K := ↥K) (dy (D := D) (B := B) P) x z : ℝ) +
        ((y : ℝ) - (z : ℝ)) ^ 2 * R (x : ℝ) (y : ℝ) (z : ℝ) := by
  let R (x y z : ℝ) := ∑ i, ∑ j, (P i j : ℝ) * x ^ i.val * powRest j.val y z
  refine ⟨R, ?_, ?_⟩
  · refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (continuous_const.mul (continuous_fst.pow _)).mul (powRest_continuous j.val)
  intro x y z
  rw [eval_dy_eq]
  change K.subtype (evalAux P x y) = K.subtype (evalAux P x z) +
    ((y : ℝ) - (z : ℝ)) *
      K.subtype (∑ i, ∑ j, P i j * x ^ i.val * ((j.val : K) * z ^ (j.val - 1))) +
    ((y : ℝ) - (z : ℝ)) ^ 2 * R x y z
  simp only [evalAux, R, map_sum, map_mul, map_pow, map_natCast, Subfield.subtype_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [taylor_pow j.val (y : ℝ) (z : ℝ)]
  ring

end

end Kepler.Fib

end ArchivoKeplerTaylor

-- V2/Jet.lean
section ArchivoV2Jet

/-! # Un auxiliar con coeficientes en el subanillo de partida

Se resuelve el sistema sobre el subcuerpo generado por el subanillo.
Al limpiar los denominadores, un mismo escalar no nulo multiplica
tanto el auxiliar como su derivada en la segunda variable.
-/


namespace Kepler.Moving

open Polynomial Kepler.Fib

variable {K : Type} [Field K]

lemma shifted_power_mem (R : Subring K) (f : Polynomial K)
    (hf : ∀ i, f.coeff i ∈ R) (i j : ℕ) :
    ∀ r, (X ^ i * f ^ j).coeff r ∈ R := by
  induction j with
  | zero =>
    intro r
    rw [pow_zero, mul_one, coeff_X_pow]
    split
    · exact R.one_mem
    · exact R.zero_mem
  | succ j ih =>
    intro r
    rw [pow_succ, ← mul_assoc, coeff_mul]
    exact R.sum_mem fun a _ => R.mul_mem (ih a.1) (hf a.2)

/-- La sustitución conserva los coeficientes en el subanillo. -/
lemma composed_mem (R : Subring K) {m n : ℕ}
    (P : Fin m → Fin n → K) (f : Polynomial K)
    (hP : ∀ i j, P i j ∈ R) (hf : ∀ i, f.coeff i ∈ R) :
    ∀ r, (composed P f).coeff r ∈ R := by
  intro r
  rw [coeff_composed]
  exact R.sum_mem fun i _ => R.sum_mem fun j _ =>
    R.mul_mem (hP i j) (shifted_power_mem R f hf i.val j.val r)

lemma common_denominator (R : Subring K) {ι : Type} [Finite ι]
    (q : ι → Subfield.closure (R : Set K)) :
    ∃ d : K, d ≠ 0 ∧ ∀ i, d * (q i : K) ∈ R := by
  classical
  let _ := Fintype.ofFinite ι
  have hden (i : ι) : ∃ b : K, b ≠ 0 ∧ b ∈ R ∧ b * (q i : K) ∈ R := by
    have h := Subfield.mem_closure_iff.mp (q i).property
    rw [Subring.closure_eq] at h
    obtain ⟨a, ha, b, hb, hab⟩ := h
    by_cases hz : b = 0
    · refine ⟨1, one_ne_zero, R.one_mem, ?_⟩
      rw [← hab, hz, div_zero, mul_zero]
      exact R.zero_mem
    · refine ⟨b, hz, hb, ?_⟩
      rw [← hab, mul_div_cancel₀ a hz]
      exact ha
  choose b hb using hden
  refine ⟨∏ i, b i, Finset.prod_ne_zero_iff.mpr (fun i _ => (hb i).1), ?_⟩
  intro i
  rw [← Finset.prod_erase_mul Finset.univ b (Finset.mem_univ i), mul_assoc]
  exact R.mul_mem (R.prod_mem fun j _ => (hb j).2.1) (hb i).2.2

/-- Anulación de los primeros D²B coeficientes con un auxiliar integral
sobre el subanillo elegido y derivada de orden estrictamente menor. -/
theorem integral_jet [CharZero K] (R : Subring K) {D B : ℕ}
    (hD : 0 < D) (hB : 0 < B) (f : Polynomial K) (hf : ∀ i, f.coeff i ∈ R) :
    ∃ P : Fin (D * B) → Fin (D + 1) → K,
      (∀ i j, P i j ∈ R) ∧
      (∀ r : ℕ, r < D ^ 2 * B → (composed P f).coeff r = 0) ∧
      ∃ r : ℕ, r < D ^ 2 * B ∧
        (composed (dy (D := D) (B := B) P) f).coeff r ≠ 0 := by
  let L := Subfield.closure (R : Set K)
  let M (r : Fin (D ^ 2 * B)) (i : Fin (D * B)) (j : Fin (D + 1)) : L :=
    ⟨(X ^ i.val * f ^ j.val).coeff r.val,
      Subfield.subset_closure (shifted_power_mem R f hf i.val j.val r.val)⟩
  have hM (r : Fin (D ^ 2 * B)) (i : Fin (D * B)) :
      M r i 0 = if r.val = i.val then 1 else 0 := by
    apply L.subtype_injective
    rw [apply_ite L.subtype, map_one, map_zero]
    change (X ^ i.val * f ^ (0 : Fin (D + 1)).val).coeff r.val = _
    rw [Fin.val_zero, pow_zero, mul_one, coeff_X_pow]
  obtain ⟨Q, _, hQ, r, hr⟩ := simple_jet hD hB M hM
  obtain ⟨d, hd, hdQ⟩ := common_denominator R
    (fun ij : Fin (D * B) × Fin (D + 1) => Q ij.1 ij.2)
  let liftP (A : Fin (D * B) → Fin (D + 1) → L) :=
    fun i j => d * L.subtype (A i j)
  have hcoeff (A : Fin (D * B) → Fin (D + 1) → L) (s : Fin (D ^ 2 * B)) :
      (composed (liftP A) f).coeff s.val =
        d * L.subtype (∑ i, ∑ j, A i j * M s i j) := by
    rw [coeff_composed]
    simp only [map_sum, map_mul, Finset.mul_sum, liftP, mul_assoc]
    rfl
  have hdy : dy (D := D) (B := B) (liftP Q) =
      liftP (dy (D := D) (B := B) Q) := by
    funext i j
    unfold liftP dy
    split
    · rw [map_mul, map_natCast, mul_left_comm]
    · rw [map_zero, mul_zero]
  refine ⟨liftP Q, fun i j => hdQ (i, j), ?_, r.val, r.isLt, ?_⟩
  · intro s hs
    exact (hcoeff Q ⟨s, hs⟩).trans (by rw [hQ, map_zero, mul_zero])
  · rw [hdy, hcoeff]
    exact mul_ne_zero hd ((map_ne_zero_iff L.subtype L.subtype_injective).mpr hr)

end Kepler.Moving

end ArchivoV2Jet

-- V2/Cancel.lean
section ArchivoV2Cancel

/-! # Separación de los dos órdenes en un cuerpo ordenado -/


namespace Kepler.Moving

open Kepler.Fib

variable {K : Type} [Field K]

/-- El resto en un monomio se obtiene por recurrencia sin efectuar divisiones. -/
def restPow : ℕ → K → K → K
  | 0, _, _ => 0
  | j + 1, y, z => y * restPow j y z + (j : K) * z ^ (j - 1)

lemma nat_mem (S : Subring K) (n : ℕ) : (n : K) ∈ S := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact S.add_mem ih S.one_mem

lemma restPow_mem {S : Subring K} {y z : K} (hy : y ∈ S) (hz : z ∈ S) (j : ℕ) :
    restPow j y z ∈ S := by
  induction j with
  | zero => exact S.zero_mem
  | succ j ih =>
    exact S.add_mem (S.mul_mem hy ih) (S.mul_mem (nat_mem S j) (S.pow_mem hz _))

lemma expand_pow (j : ℕ) (y z : K) :
    y ^ j = z ^ j + (y - z) * ((j : K) * z ^ (j - 1)) +
      (y - z) ^ 2 * restPow j y z := by
  induction j with
  | zero => simp [restPow]
  | succ j ih =>
    rw [pow_succ y, ih, restPow, Nat.cast_succ, Nat.add_sub_cancel]
    cases j with
    | zero => simp; ring
    | succ j =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring

theorem expand_aux {S : Subring K} {D B : ℕ}
    (P : Fin (D * B) → Fin (D + 1) → K) (hp : ∀ i j, P i j ∈ S)
    {x y z : K} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    ∃ r ∈ S, evalAux P x y = evalAux P x z +
      (y - z) * evalAux (dy (D := D) (B := B) P) x z + (y - z) ^ 2 * r := by
  refine ⟨∑ i, ∑ j, P i j * x ^ i.val * restPow j.val y z, ?_, ?_⟩
  · refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
    exact S.mul_mem (S.mul_mem (hp i j) (S.pow_mem hx _)) (restPow_mem hy hz _)
  rw [eval_dy_eq]
  simp only [evalAux, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [expand_pow j.val y z]
  ring

/-- Divisibilidad por U ^ n, con cociente en S. -/
def Scaled (S : Subring K) (U : K) (n : ℕ) (x : K) : Prop :=
  ∃ v ∈ S, x = U ^ n * v

/-- El coeficiente principal tiene su inverso en S. -/
def Initial (S : Subring K) (U : K) (n : ℕ) (x : K) : Prop :=
  ∃ a ∈ S, a ≠ 0 ∧ a⁻¹ ∈ S ∧ ∃ v ∈ S, x = U ^ n * (a + U * v)

variable {R S : Subring K} {U x y : K} {i j : ℕ}

lemma Scaled.weaken (hx : Scaled S U i x) (hu : U ∈ S) (hle : j ≤ i) :
    Scaled S U j x := by
  obtain ⟨v, hv, rfl⟩ := hx
  refine ⟨U ^ (i - j) * v, S.mul_mem (S.pow_mem hu _) hv, ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]

lemma Initial.scaled (hx : Initial S U i x) (hu : U ∈ S) : Scaled S U i x := by
  obtain ⟨a, ha, _, _, v, hv, rfl⟩ := hx
  exact ⟨_, S.add_mem ha (S.mul_mem hu hv), rfl⟩

lemma Initial.add_higher (hx : Initial S U i x) (hy : Scaled S U j y)
    (hu : U ∈ S) (hlt : i < j) : Initial S U i (x + y) := by
  obtain ⟨a, ha, h0, hi, v, hv, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy.weaken hu (show i + 1 ≤ j from hlt)
  refine ⟨a, ha, h0, hi, v + t, S.add_mem hv ht, ?_⟩
  rw [pow_succ]
  ring

lemma Initial.shift (hx : Initial S U i x) {c : K}
    (hc : c ∈ S) (hci : c⁻¹ ∈ S) (hc0 : c ≠ 0) (w : ℕ) :
    Initial S U (w + i) (U ^ w * c * x) := by
  obtain ⟨a, ha, h0, hi, v, hv, rfl⟩ := hx
  refine ⟨c * a, S.mul_mem hc ha, mul_ne_zero hc0 h0, ?_, c * v, S.mul_mem hc hv, ?_⟩
  · rw [mul_inv_rev]
    exact S.mul_mem hi hci
  rw [pow_add]
  ring

lemma Initial.ne_zero [LinearOrder K] [IsStrictOrderedRing K]
    (hx : Initial S U i x) (hu : 0 < U) (htiny : ∀ v : K, v ∈ S → |U * v| < 1) :
    x ≠ 0 := by
  obtain ⟨a, _, ha, hi, v, hv, rfl⟩ := hx
  refine mul_ne_zero (pow_ne_zero i hu.ne') ?_
  intro h
  have he : U * (v * a⁻¹) = -1 := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_right h, neg_mul, mul_inv_cancel₀ ha]
  have ht := htiny _ (S.mul_mem hv hi)
  rw [he, abs_neg, abs_one] at ht
  exact lt_irrefl _ ht

lemma eval_mem_subring (p : Polynomial K) (hp : ∀ n, p.coeff n ∈ S) (hx : x ∈ S) :
    p.eval x ∈ S := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  exact S.sum_mem fun i _ => S.mul_mem (hp i) (S.pow_mem hx i)

/-- Extraer el primer término de una evaluación en U ^ b. -/
lemma initial_poly (hrs : R ≤ S) (hinv : ∀ z : K, z ∈ R → z ≠ 0 → z⁻¹ ∈ S)
    (hu : U ∈ S) {b : ℕ} (hb : 0 < b) (p : Polynomial K) (hp : ∀ n, p.coeff n ∈ R)
    (h : p.support.Nonempty) :
    ∃ m ∈ p.support, (∀ i ∈ p.support, m ≤ i) ∧ Initial S U (b * m) (p.eval (U ^ b)) := by
  let m := p.support.min' h
  have hm : m ∈ p.support := Finset.min'_mem _ _
  have hmin : ∀ i ∈ p.support, m ≤ i := fun i hi => Finset.min'_le _ i hi
  have hne := Polynomial.mem_support_iff.mp hm
  refine ⟨m, hm, hmin, p.coeff m, hrs (hp m), hne, hinv _ (hp m) hne,
    ∑ i ∈ p.support.erase m, p.coeff i * U ^ (b * i - (b * m + 1)), ?_, ?_⟩
  · exact S.sum_mem fun i _ => S.mul_mem (hrs (hp i)) (S.pow_mem hu _)
  rw [Polynomial.eval_eq_sum, Polynomial.sum, ← Finset.add_sum_erase _ _ hm, mul_add]
  congr 1
  · rw [← pow_mul, mul_comm]
  rw [← mul_assoc, ← pow_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hl : m < i := lt_of_le_of_ne (hmin i (Finset.mem_of_mem_erase hi))
    (Ne.symm (Finset.ne_of_mem_erase hi))
  have hbi : b * m + 1 ≤ b * i := Nat.mul_lt_mul_of_pos_left hl hb
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hbi, pow_mul]

/-- La derivada de orden j aporta orden w + b * j. Los órdenes de la
sustitución polinómica son múltiplos de b, así que el menor no se cancela. -/
theorem noncancel [LinearOrder K] [IsStrictOrderedRing K]
    (R S : Subring K) (hrs : R ≤ S) (hinv : ∀ x : K, x ∈ R → x ≠ 0 → x⁻¹ ∈ S)
    {U : K} (htiny : ∀ x : K, x ∈ S → |U * x| < 1) (hU : 0 < U) (huS : U ∈ S)
    {b w D B : ℕ} (hb : 0 < b) (hw : 0 < w) (hD : 0 < D) (hB : 0 < B)
    (hnd : ¬ b ∣ w) (hgap : b * (D ^ 2 * B) < w)
    (f : Polynomial K) (hf : ∀ i, f.coeff i ∈ R)
    {Y c : K} (hY : Y - f.eval (U ^ b) = U ^ w * c)
    (hc : c ∈ S) (hci : c⁻¹ ∈ S) (hc0 : c ≠ 0) :
    ∃ P : Fin (D * B) → Fin (D + 1) → K, (∀ i j, P i j ∈ R) ∧
      let z := evalAux P (U ^ b) Y
      z ≠ 0 ∧ ∃ v ∈ S, z = U ^ (b * (D ^ 2 * B)) * v := by
  obtain ⟨P, hP, hvan, r, hr, hne⟩ := integral_jet R hD hB f hf
  let p := composed P f
  let q := composed (dy (D := D) (B := B) P) f
  have hp : ∀ i, p.coeff i ∈ R := composed_mem R P f hP hf
  have hdp : ∀ i j, dy (D := D) (B := B) P i j ∈ R := by
    intro i j
    unfold dy
    split
    · exact R.mul_mem (nat_mem R _) (hP i _)
    · exact R.zero_mem
  have hq : ∀ i, q.coeff i ∈ R := composed_mem R _ f hdp hf
  have hz : f.eval (U ^ b) ∈ S :=
    eval_mem_subring f (fun i => hrs (hf i)) (S.pow_mem huS b)
  have hy : Y ∈ S := by
    rw [sub_eq_iff_eq_add.mp hY]
    exact S.add_mem (S.mul_mem (S.pow_mem huS w) hc) hz
  obtain ⟨t, ht, htay⟩ := expand_aux P (fun i j => hrs (hP i j)) (S.pow_mem huS b) hy hz
  rw [← eval_composed, ← eval_composed, hY, add_assoc] at htay
  -- La suma de la corrección lineal y el resto tiene orden exacto w + b * j.
  have hrq : r ∈ q.support := Polynomial.mem_support_iff.mpr hne
  obtain ⟨j, _, hmin, hj⟩ := initial_poly hrs hinv huS hb q hq ⟨r, hrq⟩
  have hjlt : b * j < w :=
    (Nat.mul_lt_mul_of_pos_left ((hmin r hrq).trans_lt hr) hb).trans hgap
  have hrest : Scaled S U (w + w) ((U ^ w * c) ^ 2 * t) := by
    refine ⟨c ^ 2 * t, S.mul_mem (S.pow_mem hc _) ht, ?_⟩
    rw [pow_add]
    ring
  have hcorr := (hj.shift hc hci hc0 w).add_higher hrest huS (Nat.add_lt_add_left hjlt w)
  have htarget : b * (D ^ 2 * B) ≤ w + b * j := by omega
  refine ⟨P, hP, ?_⟩
  dsimp only
  rw [htay]
  -- Si la sustitución inicial es cero sólo queda la corrección.
  by_cases hps : p.support.Nonempty
  · obtain ⟨m, hm, _, hmlead⟩ := initial_poly hrs hinv huS hb p hp hps
    have hlow : D ^ 2 * B ≤ m := by
      by_contra! hl
      exact (Polynomial.mem_support_iff.mp hm) (hvan m hl)
    have hdiff : b * m ≠ w + b * j := by
      intro heq
      apply hnd
      refine ⟨m - j, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    rcases lt_or_gt_of_ne hdiff with hlt | hgt
    · have h := hmlead.add_higher (hcorr.scaled huS) huS hlt
      exact ⟨h.ne_zero hU htiny, (h.scaled huS).weaken huS (Nat.mul_le_mul_left b hlow)⟩
    · rw [add_comm (Polynomial.eval _ _)]
      have h := hcorr.add_higher (hmlead.scaled huS) huS hgt
      exact ⟨h.ne_zero hU htiny, (h.scaled huS).weaken huS htarget⟩
  · have hz0 : p.eval (U ^ b) = 0 := by
      simp [Polynomial.eval_eq_sum, Polynomial.sum, Finset.not_nonempty_iff_eq_empty.mp hps]
    rw [show (composed P f).eval (U ^ b) = 0 from hz0, zero_add]
    exact ⟨hcorr.ne_zero hU htiny, (hcorr.scaled huS).weaken huS htarget⟩

end Kepler.Moving

end ArchivoV2Cancel

-- Kepler/Field.lean
section ArchivoKeplerField

/-! A single real number field for the putatively algebraic sum and Binet's constants. -/


namespace Kepler.Fib

open IntermediateField

/-- The two generators are integral over ℚ, and the inverse of the golden ratio
belongs to their field by the formula for the golden ratio. -/
theorem field_of_sum (S : ℝ) (hs : IsAlgebraic ℚ S) :
    ∃ K : Subfield ℝ, NumberField K ∧ S ∈ K ∧ Real.sqrt 5 ∈ K ∧ Real.goldenRatio⁻¹ ∈ K := by
  have h5 : IsIntegral ℚ (Real.sqrt 5) := by
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    simpa using (isIntegral_natCast (R := ℚ) (B := ℝ) 5)
  let F := IntermediateField.adjoin ℚ ({S, Real.sqrt 5} : Set ℝ)
  have : FiniteDimensional ℚ F := finiteDimensional_adjoin_pair hs.isIntegral h5
  have hF : NumberField F := {}
  have hS : S ∈ F.toSubfield := mem_adjoin_pair_left ℚ S (Real.sqrt 5)
  have hsqrt : Real.sqrt 5 ∈ F.toSubfield := mem_adjoin_pair_right ℚ S (Real.sqrt 5)
  refine ⟨F.toSubfield, hF, hS, hsqrt, ?_⟩
  exact F.toSubfield.inv_mem
    (F.toSubfield.div_mem (F.toSubfield.add_mem F.toSubfield.one_mem hsqrt)
      (by simp))

end Kepler.Fib

end ArchivoKeplerField

-- Kepler/Binet.lean
section ArchivoKeplerBinet

/-! Binet's formula on the reciprocal side and a geometric bound on every subsequence. -/


namespace Kepler.Fib

/-- The contracting real parameter for Binet's formula. -/
noncomputable def t : ℝ := Real.goldenRatio⁻¹

theorem t_pos : 0 < t := inv_pos.mpr Real.goldenRatio_pos

theorem t_lt_one : t < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

/-- The denominator in the reciprocal expansion stays uniformly away from zero. -/
theorem denom_ge (n : ℕ) (hn : 0 < n) :
    1 - t ≤ 1 - (-1 : ℝ)^n * t^(2*n) := by
  have hs : (-1 : ℝ)^n ≤ 1 := (le_abs_self _).trans_eq (abs_neg_one_pow _)
  apply sub_le_sub_left
  exact (mul_le_of_le_one_left (pow_nonneg t_pos.le _) hs).trans
    (pow_le_of_le_one t_pos.le t_lt_one.le (Nat.mul_pos (by decide) hn).ne')

/-- Binet's formula for reciprocal Fibonacci numbers, with the alternating sign retained. -/
theorem binet_recip (n : ℕ) (hn : 0 < n) :
    1 / (Nat.fib n : ℝ) / Real.sqrt 5 = t^n / (1 - (-1 : ℝ)^n * t^(2*n)) := by
  have hs : 0 < Real.sqrt 5 := by positivity
  have hf : 0 < (Nat.fib n : ℝ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr hn)
  have hd := lt_of_lt_of_le (sub_pos.mpr t_lt_one) (denom_ge n hn)
  have hc : Real.goldenConj = -1 * t := by
    rw [neg_one_mul, t, Real.inv_goldenRatio, neg_neg]
  have hi : t^n * Real.goldenRatio^n = 1 := by
    rw [← mul_pow, t, inv_mul_cancel₀ Real.goldenRatio_ne_zero, one_pow]
  rw [← div_mul_eq_div_div, div_eq_div_iff (mul_pos hf hs).ne' hd.ne', one_mul,
    Real.coe_fib_eq, div_mul_cancel₀ _ hs.ne', mul_sub, hi, hc, mul_pow, two_mul, pow_add]
  ring

/-- The convention of division by zero in ℝ gives the term at index zero the value zero. -/
theorem series_summable {u : ℕ → ℕ} (hu : StrictMono u) :
    Summable (fun k => 1 / (Nat.fib (u k) : ℝ)) := by
  have ht := summable_geometric_of_lt_one t_pos.le t_lt_one
  have major := ((ht.comp_injective hu.injective).div_const (1 - t)).mul_right (Real.sqrt 5)
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ major
  intro k
  change 1 / (Nat.fib (u k) : ℝ) ≤ (t^(u k) / (1 - t)) * Real.sqrt 5
  rw [← div_le_iff₀ (show 0 < Real.sqrt 5 by positivity)]
  rcases Nat.eq_zero_or_pos (u k) with h | h
  · rw [h]
    simp only [Nat.fib_zero, Nat.cast_zero, div_zero, zero_div]
    exact div_nonneg (pow_nonneg t_pos.le _) (sub_pos.mpr t_lt_one).le
  · rw [binet_recip _ h]
    exact div_le_div_of_nonneg_left (pow_nonneg t_pos.le _) (sub_pos.mpr t_lt_one)
      (denom_ge _ h)

end Kepler.Fib

end ArchivoKeplerBinet

-- Kepler/Indices.lean
section ArchivoKeplerIndices

/-!
# Ventanas de índices en la razón 3/2

El índice `k = 0` corresponde al primer término, de exponente dos. La
escala doble mantiene pares los pesos del bloque y deja impar el siguiente.
-/


open Filter

namespace Kepler.Fib

def idx (k : ℕ) : ℕ := 3 ^ (k + 2) / 2 ^ (k + 2)

def scale (L : ℕ) : ℕ := 2 ^ (L + 1)

def weight (L j : ℕ) : ℕ := 3 ^ j * 2 ^ (L + 1 - j)

def step (L k : ℕ) : ℕ := idx k / scale L

def offset (L k j : ℕ) : ℕ := idx (k + j) - step L k * weight L j

theorem scale_pos (L : ℕ) : 0 < scale L := Nat.two_pow_pos _

theorem weight_pos (L j : ℕ) : 0 < weight L j := by
  unfold weight
  positivity

theorem idx_ge_two (k : ℕ) : 2 ≤ idx k := by
  unfold idx
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k.succ + 2 = k + 2 + 1 by omega, pow_succ 2 (k + 2), pow_succ 3 (k + 2)]
    omega

theorem idx_strictMono : StrictMono idx := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h₁ : idx k * 2 ^ (k + 2) ≤ 3 ^ (k + 2) := Nat.div_mul_le_self _ _
  have h₂ : 2 * 2 ^ (k + 2) ≤ 3 ^ (k + 2) :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp (idx_ge_two k)
  change idx k + 1 ≤ 3 ^ (k + 1 + 2) / 2 ^ (k + 1 + 2)
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
  rw [show k + 1 + 2 = k + 2 + 1 by omega, pow_succ 2 (k + 2), pow_succ 3 (k + 2)]
  nlinarith

theorem idx_tendsto : Tendsto idx atTop atTop := idx_strictMono.tendsto_atTop

theorem step_tendsto (L : ℕ) : Tendsto (step L) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  exact (tendsto_atTop.mp idx_tendsto (n * scale L)).mono fun _ h =>
    (Nat.le_div_iff_mul_le (scale_pos L)).mpr h

theorem step_eq (L k : ℕ) :
    step L k = 3 ^ (k + 2) / (2 ^ (k + 2) * scale L) := by
  unfold step idx
  exact Nat.div_div_eq_div_mul _ _ _

theorem weight_mul_pow {L j : ℕ} (hj : j ≤ L + 1) :
    weight L j * 2 ^ j = 3 ^ j * scale L := by
  unfold weight scale
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj]

theorem idx_window {L j : ℕ} (k : ℕ) (hj : j ≤ L + 1) :
    idx (k + j) = 3 ^ (k + 2) * weight L j / (2 ^ (k + 2) * scale L) := by
  unfold idx weight scale
  rw [show k + j + 2 = k + 2 + j by omega, pow_add 3 (k + 2) j, pow_add 2 (k + 2) j,
    ← Nat.mul_div_mul_right _ _ (Nat.two_pow_pos (L + 1 - j)),
    mul_assoc, mul_assoc (2 ^ (k + 2)), ← pow_add 2 j _, Nat.add_sub_of_le hj]

theorem mul_div_bounds (a w : ℕ) {b : ℕ} (hb : 0 < b) (hw : 0 < w) :
    a / b * w ≤ a * w / b ∧ a * w / b < a / b * w + w := by
  constructor
  · apply (Nat.le_div_iff_mul_le hb).mpr
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right w (Nat.div_mul_le_self _ _)
  · apply (Nat.div_lt_iff_lt_mul hb).mpr
    have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_div_mul_add (a := a) hb) hw
    rwa [Nat.add_mul, Nat.mul_right_comm (a / b), Nat.mul_comm b w,
      ← Nat.add_mul] at h

theorem idx_bounds {L j : ℕ} (k : ℕ) (hj : j ≤ L + 1) :
    step L k * weight L j ≤ idx (k + j) ∧
      idx (k + j) < step L k * weight L j + weight L j := by
  rw [idx_window k hj, step_eq]
  exact mul_div_bounds _ _ (Nat.mul_pos (Nat.two_pow_pos _) (scale_pos L)) (weight_pos L j)

theorem idx_decomp {L j : ℕ} (k : ℕ) (hj : j ≤ L + 1) :
    idx (k + j) = step L k * weight L j + offset L k j :=
  (Nat.add_sub_of_le (idx_bounds k hj).1).symm

theorem offset_lt {L j : ℕ} (k : ℕ) (hj : j ≤ L + 1) :
    offset L k j < weight L j := by
  unfold offset
  have h := idx_bounds k hj
  omega

theorem weight_even {L j : ℕ} (hj : j ≤ L) : Even (weight L j) := by
  unfold weight
  exact (even_two.pow_of_ne_zero (show L + 1 - j ≠ 0 by omega)).mul_left _

theorem weight_last (L : ℕ) : weight L (L + 1) = 3 ^ (L + 1) := by
  simp [weight]

theorem weight_last_odd (L : ℕ) : Odd (weight L (L + 1)) := by
  rw [weight_last]
  exact (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow

/-- Sobre una única subsucesión creciente quedan fijos todos los residuos y
las paridades de los índices. Se incluye el primer término omitido. -/
theorem exists_frozen_window (L : ℕ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ n j : ℕ, j ≤ L + 1 →
        offset L (σ n) j = offset L (σ 0) j ∧
        idx (σ n + j) % 2 = idx (σ 0 + j) % 2 := by
  let color (k : ℕ) (j : Fin (L + 2)) : Fin (weight L j.val) × Fin 2 :=
    (⟨offset L k j.val, offset_lt k (show j.val ≤ L + 1 from Nat.le_of_lt_succ j.isLt)⟩,
      ⟨idx (k + j.val) % 2, Nat.mod_lt _ (by decide)⟩)
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber color
  have hfreq : ∃ᶠ k in atTop, color k = c := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨k, hk, hn⟩ := (Set.infinite_coe_iff.mp hc).exists_notMem_finite
      (Set.finite_lt_nat N)
    exact ⟨k, le_of_not_gt hn, hk⟩
  obtain ⟨σ, hσ, heq⟩ := extraction_of_frequently_atTop hfreq
  refine ⟨σ, hσ, fun n j hj => ?_⟩
  have he := congrFun ((heq n).trans (heq 0).symm) (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (L + 2))
  exact ⟨congrArg (fun p => p.1.val) he, congrArg (fun p => p.2.val) he⟩

end Kepler.Fib

end ArchivoKeplerIndices

-- Kepler/Tail.lean
section ArchivoKeplerTail

/-! A uniform archimedean bound on all conjugates of the normalized tails. -/


namespace Kepler.Fib

/-- Subtract the first k reciprocal Fibonacci terms in K, then divide by w. -/
noncomputable def tailK {K : Type} [Field K] (s w : K) (k : ℕ) : K :=
  (s - ∑ i ∈ Finset.range k, 1 / (Nat.fib (idx i) : K)) / w

/-- One constant works for every index and every complex embedding of the fixed field. -/
theorem tail_conjugates {K : Type} [Field K] [NumberField K] (s w a : K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ : K →ₐ[ℚ] ℂ) (k : ℕ),
      ‖σ (tailK s w k)‖ ≤ C ∧ ‖σ a‖ ≤ C := by
  let S := ∑' i, 1 / (Nat.fib (idx i) : ℝ)
  let B (σ : K →ₐ[ℚ] ℂ) := max ((‖σ s‖ + S) * ‖σ (w⁻¹)‖) ‖σ a‖
  obtain ⟨b, hb⟩ := Finite.bddAbove_range B
  refine ⟨max 1 b, le_max_left _ _, fun σ k => ?_⟩
  have hB : B σ ≤ max 1 b := (hb (Set.mem_range_self σ)).trans (le_max_right _ _)
  have hp : ‖σ (∑ i ∈ Finset.range k, 1 / (Nat.fib (idx i) : K))‖ ≤ S := by
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    simp only [map_div₀, map_natCast, map_one, norm_div, norm_one, Complex.norm_natCast]
    exact (series_summable idx_strictMono).sum_le_tsum _ (fun i _ => by positivity)
  refine ⟨?_, (le_max_right _ _).trans hB⟩
  rw [tailK, div_eq_mul_inv, map_mul, norm_mul, map_sub]
  refine le_trans ?_ ((le_max_left _ _).trans hB)
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add_right hp _))
    (norm_nonneg _)

end Kepler.Fib

end ArchivoKeplerTail

-- Kepler/Denom.lean
section ArchivoKeplerDenom

/-! Denominador y numerador explícitos del prefijo de Fibonacci. -/


open Finset

namespace Kepler.Fib

/-- A common denominator for the first k reciprocal Fibonacci numbers on the list u. -/
def prefixDen (u : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∏ i ∈ range k, Nat.fib (u i)

/-- The numerator is computed in the natural numbers, independently of the target field. -/
def prefixNum (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => prefixNum u k * Nat.fib (u k) + prefixDen u k

theorem prefixDen_succ (u : ℕ → ℕ) (k : ℕ) :
    prefixDen u (k + 1) = prefixDen u k * Nat.fib (u k) := by
  exact prod_range_succ _ k

theorem prefixDen_pos {u : ℕ → ℕ} (hu : ∀ k, 0 < u k) (k : ℕ) :
    0 < prefixDen u k := by
  induction k with
  | zero => simp [prefixDen]
  | succ k ih =>
    rw [prefixDen_succ]
    exact Nat.mul_pos ih (Nat.fib_pos.mpr (hu k))

theorem fib_le_two_pow (n : ℕ) : Nat.fib n ≤ 2 ^ n := by
  have h : Nat.fib (n + 1) ≤ 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.fib_add_two, pow_succ, mul_two]
      exact Nat.add_le_add (Nat.fib_le_fib_succ.trans ih) ih
  exact Nat.fib_le_fib_succ.trans h

theorem prefixDen_le (u : ℕ → ℕ) (k : ℕ) :
    prefixDen u k ≤ 2 ^ (∑ i ∈ range k, u i) := by
  induction k with
  | zero => simp [prefixDen]
  | succ k ih =>
    rw [prefixDen_succ, sum_range_succ, pow_add]
    exact Nat.mul_le_mul ih (fib_le_two_pow (u k))

/-- The same integral numerator works over every field of characteristic zero. -/
theorem prefixDen_clear {u : ℕ → ℕ} (hu : ∀ k, 0 < u k) (k : ℕ)
    {K : Type*} [Field K] [CharZero K] :
    (prefixDen u k : K) * (∑ i ∈ range k, 1 / (Nat.fib (u i) : K)) =
      (prefixNum u k : K) := by
  induction k with
  | zero => simp [prefixNum]
  | succ k ih =>
    have hf : (Nat.fib (u k) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (hu k)).ne'
    rw [prefixDen_succ, sum_range_succ, prefixNum, Nat.cast_mul, Nat.cast_add,
      Nat.cast_mul, mul_add, mul_right_comm, ih, mul_assoc, one_div, mul_inv_cancel₀ hf, mul_one]

theorem prefixDen_exists {u : ℕ → ℕ} (hu : ∀ k, 0 < u k) (k : ℕ) :
    ∃ m : ℕ, ∀ K : Type, ∀ [Field K] [CharZero K],
      (prefixDen u k : K) * (∑ i ∈ range k, 1 / (Nat.fib (u i) : K)) = (m : K) := by
  refine ⟨prefixNum u k, ?_⟩
  intro K _ _
  exact prefixDen_clear hu k

theorem prefixDen_exists_in {u : ℕ → ℕ} (hu : ∀ k, 0 < u k) (k : ℕ)
    {K : Type*} [Field K] [CharZero K] :
    ∃ m : ℕ, (prefixDen u k : K) * (∑ i ∈ range k, 1 / (Nat.fib (u i) : K)) = (m : K) :=
  ⟨prefixNum u k, prefixDen_clear hu k⟩

end Kepler.Fib

end ArchivoKeplerDenom

-- Kepler/TailClear.lean
section ArchivoKeplerTailClear

/-! Integridad del parámetro de Binet y de la cola normalizada. -/


namespace Kepler.Fib

/-- A fixed denominator for s/w and w⁻¹, times the denominator of the prefix,
clears the normalized tail for every k. -/
theorem tail_clear {K : Type} [Field K] [NumberField K] (s w : K) :
    ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ,
      IsIntegral ℤ (((d * prefixDen idx k : ℕ) : K) * tailK s w k) := by
  obtain ⟨d, hd, h⟩ := clear_finite (fun i : Bool => if i then s / w else w⁻¹)
  have hs : IsIntegral ℤ ((d : K) * (s / w)) := h true
  have hw : IsIntegral ℤ ((d : K) * w⁻¹) := h false
  have hu : ∀ k, 0 < idx k := fun k => Nat.lt_of_lt_of_le (by decide) (idx_ge_two k)
  refine ⟨d, hd, fun k => ?_⟩
  have heq : (((d * prefixDen idx k : ℕ) : K) * tailK s w k) =
      ((d : K) * (s / w)) * (prefixDen idx k : K) -
      ((d : K) * w⁻¹) * (prefixNum idx k : K) := by
    rw [← prefixDen_clear (K := K) hu k, Nat.cast_mul, tailK]
    simp only [div_eq_mul_inv]
    ring
  rw [heq]
  exact (hs.mul (isIntegral_natCast _)).sub (hw.mul (isIntegral_natCast _))

open Polynomial in
/-- The real parameter of the reciprocal Binet formula satisfies X² + X − 1 = 0. -/
theorem t_integral {K : Subfield ℝ} (a : K) (ha : (a : ℝ) = t) : IsIntegral ℤ a := by
  refine ⟨X ^ 2 + (X - C (1 : ℤ)), monic_X_pow_add ?_, ?_⟩
  · rw [degree_X_sub_C]
    norm_num
  · rw [eval₂_add, eval₂_X_pow, eval₂_sub, eval₂_X, eval₂_C, map_one]
    apply Subtype.ext
    change (a : ℝ) ^ 2 + ((a : ℝ) - 1) = 0
    rw [ha, t, Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq]
    ring

end Kepler.Fib

end ArchivoKeplerTailClear

-- Kepler/Norm.lean
section ArchivoKeplerNorm

/-! Separation by the algebraic norm in a fixed number field. -/


namespace Kepler.Fib

/-- The norm of a nonzero algebraic integer is a nonzero rational integer. -/
theorem norm_ge_one {K : Type} [Field K] [NumberField K] (x : K)
    (hi : IsIntegral ℤ x) (hx : x ≠ 0) : 1 ≤ |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hi)
  have hn0 : n ≠ 0 := by
    intro h
    apply (Algebra.norm_ne_zero_iff.mpr hx : Algebra.norm ℚ x ≠ 0)
    rw [← hn, h, map_zero]
  rw [← hn, eq_intCast, Rat.cast_intCast, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hn0

open Finset

/-- Isolate the chosen real inclusion in the product of the conjugates of x.
Exactly [K : ℚ] - 1 factors remain to be bounded. -/
theorem liouville_norm_pred {K : Subfield ℝ} [NumberField K] (x : K)
    (hi : IsIntegral ℤ x) (hx : x ≠ 0) {R : ℝ}
    (hσ : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ R) :
    1 ≤ |(x : ℝ)| * R ^ (Module.finrank ℚ K - 1) := by
  classical
  let ι : K →ₐ[ℚ] ℂ := (Complex.ofRealHom.comp K.subtype).toRatAlgHom
  have hι : ‖ι x‖ = |(x : ℝ)| := by
    change ‖((x : ℝ) : ℂ)‖ = |(x : ℝ)|
    rw [Complex.norm_real, Real.norm_eq_abs]
  calc
    1 ≤ |((Algebra.norm ℚ x : ℚ) : ℝ)| := norm_ge_one x hi hx
    _ = ‖∏ σ : K →ₐ[ℚ] ℂ, σ x‖ := by
      rw [← Algebra.norm_eq_prod_embeddings, eq_ratCast, Complex.norm_ratCast]
    _ = |(x : ℝ)| * ∏ σ ∈ univ.erase ι, ‖σ x‖ := by
      rw [← mul_prod_erase univ (fun σ : K →ₐ[ℚ] ℂ ↦ σ x) (mem_univ ι),
        Complex.norm_mul, Complex.norm_prod, hι]
    _ ≤ |(x : ℝ)| * ∏ _σ ∈ univ.erase ι, R :=
      mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun σ _ ↦ hσ σ)) (abs_nonneg _)
    _ = |(x : ℝ)| * R ^ (Module.finrank ℚ K - 1) := by
      rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, AlgHom.card]

/-- A convenient estimate with exponent equal to the degree of the fixed field. -/
theorem liouville_norm {K : Subfield ℝ} [NumberField K] (x : K)
    (hi : IsIntegral ℤ x) (hx : x ≠ 0) {R : ℝ} (hR : 1 ≤ R)
    (hσ : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ ≤ R) :
    1 ≤ |(x : ℝ)| * R ^ (Module.finrank ℚ K) :=
  (liouville_norm_pred x hi hx hσ).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.sub_le _ _)) (abs_nonneg _))

end Kepler.Fib

end ArchivoKeplerNorm

-- Kepler/IndexBudget.lean
section ArchivoKeplerIndexBudget

/-!
# Costo de los prefijos y del primer peso omitido

Las cotas son enteras. El término constante antes de dividir por la potencia
de dos absorbe los errores de redondeo de todos los índices del prefijo.
-/


namespace Kepler.Fib

/-- La suma de los índices anteriores cuesta a lo sumo dos veces el índice actual. -/
theorem sum_idx_le_two (k : ℕ) : (∑ i ∈ Finset.range k, idx i) ≤ 2 * idx k := by
  have haux (l : ℕ) :
      ((∑ i ∈ Finset.range l, idx i) + 2) * 2 ^ (l + 2) ≤ 2 * 3 ^ (l + 2) := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hl : idx l * 2 ^ (l + 2) ≤ 3 ^ (l + 2) := Nat.div_mul_le_self _ _
      rw [Finset.sum_range_succ, show l.succ + 2 = l + 2 + 1 by omega,
        pow_succ 2 (l + 2), pow_succ 3 (l + 2)]
      nlinarith
  have hk : 3 ^ (k + 2) < idx k * 2 ^ (k + 2) + 2 ^ (k + 2) :=
    Nat.lt_div_mul_add (Nat.two_pow_pos _)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (k + 2))
  nlinarith [haux k]

/-- La ventana puede elegirse antes de extraer la subsucesión. -/
theorem exists_weight_last_gt (N : ℕ) :
    ∃ L : ℕ, N * scale L < weight L (L + 1) := by
  refine ⟨N + 2, ?_⟩
  rw [weight_last]
  have hN : N < idx (N + 1) := idx_strictMono.id_le (N + 1)
  have hpow : idx (N + 1) * 2 ^ (N + 1 + 2) ≤ 3 ^ (N + 1 + 2) :=
    Nat.div_mul_le_self _ _
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hN (scale_pos (N + 2))) hpow

/-- Presupuesto de los errores de redondeo en un único paso. -/
theorem idx_next_bounds (k : ℕ) :
    3 * idx k ≤ 2 * idx (k + 1) + 1 ∧ 2 * idx (k + 1) ≤ 3 * idx k + 2 := by
  have h₁ : idx k * 2 ^ (k + 2) ≤ 3 ^ (k + 2) := Nat.div_mul_le_self _ _
  have h₂ : 3 ^ (k + 2) < idx k * 2 ^ (k + 2) + 2 ^ (k + 2) :=
    Nat.lt_div_mul_add (Nat.two_pow_pos _)
  have h₃ : idx (k + 1) * 2 ^ (k + 1 + 2) ≤ 3 ^ (k + 1 + 2) := Nat.div_mul_le_self _ _
  have h₄ : 3 ^ (k + 1 + 2) < idx (k + 1) * 2 ^ (k + 1 + 2) + 2 ^ (k + 1 + 2) :=
    Nat.lt_div_mul_add (Nat.two_pow_pos _)
  rw [show k + 1 + 2 = k + 2 + 1 by omega, pow_succ 2 (k + 2), pow_succ 3 (k + 2)] at h₃ h₄
  have h₅ : 3 * idx k < 2 * idx (k + 1) + 2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ (k + 2))
    nlinarith
  have h₆ : 2 * idx (k + 1) < 3 * idx k + 3 := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ (k + 2))
    nlinarith
  omega

theorem sum_idx_le (k : ℕ) : (∑ i ∈ Finset.range k, idx i) ≤ 4 * idx k + 4 := by
  have := sum_idx_le_two k
  omega

theorem idx_le_step (L k : ℕ) (h : 0 < step L k) :
    idx k ≤ 2 * scale L * step L k := by
  have hdiv : idx k < step L k * scale L + scale L :=
    Nat.lt_div_mul_add (scale_pos L)
  have hmul : scale L ≤ step L k * scale L := Nat.le_mul_of_pos_left _ h
  rw [mul_assoc, mul_comm (scale L) (step L k)]
  omega

theorem sum_idx_step_eight (L k : ℕ) (h : 0 < step L k) :
    (∑ i ∈ Finset.range k, idx i) ≤ 8 * 2 ^ L * step L k := by
  calc
    _ ≤ 2 * idx k := sum_idx_le_two k
    _ ≤ 2 * (2 * scale L * step L k) := Nat.mul_le_mul_left _ (idx_le_step L k h)
    _ = _ := by unfold scale; rw [pow_succ]; ring

theorem sum_idx_step (L k : ℕ) (h : 0 < step L k) :
    (∑ i ∈ Finset.range k, idx i) ≤ 32 * 2 ^ L * step L k := by
  exact (sum_idx_step_eight L k h).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 8 ≤ 32)))

end Kepler.Fib

end ArchivoKeplerIndexBudget

-- Kepler/PowerBudget.lean
section ArchivoKeplerPowerBudget

/-!
# Presupuesto multiplicativo para la ventana de razón 3/2

Se separan el denominador común a la potencia D y la expansión en las
dos variables. Los exponentes se comparan directamente en los naturales.
-/


namespace Kepler.Fib

theorem exponent_le {D L m : ℕ} (hD : 0 < D) (hm : 0 < m) :
    m ≤ D * 2 ^ L * m ∧ D ≤ D * 2 ^ L * m := by
  exact ⟨Nat.le_mul_of_pos_left _ (Nat.mul_pos hD (Nat.two_pow_pos L)),
    (Nat.le_mul_of_pos_right D (Nat.two_pow_pos L)).trans (Nat.le_mul_of_pos_right _ hm)⟩

theorem denom_power {R : ℝ} {a d D L k : ℕ} (hR : 2 ≤ R) (hd : (d : ℝ) ≤ R)
    (ha : (a : ℝ) ≤ R ^ step L k) (hD : 0 < D) (hm : 0 < step L k) :
    (a : ℝ) * ((d * prefixDen idx k : ℕ) : ℝ)^D ≤ R^(10 * (D * 2^L * step L k)) := by
  have hR₁ : 1 ≤ R := le_trans one_le_two hR
  have hR₀ : 0 ≤ R := zero_le_one.trans hR₁
  have hprefix : (prefixDen idx k : ℝ) ≤ R ^ (8 * 2^L * step L k) := by
    calc
      _ ≤ (2 : ℝ) ^ (∑ i ∈ Finset.range k, idx i) := by exact_mod_cast prefixDen_le idx k
      _ ≤ R ^ (∑ i ∈ Finset.range k, idx i) := pow_le_pow_left₀ (by norm_num) hR _
      _ ≤ _ := pow_le_pow_right₀ hR₁ (sum_idx_step_eight L k hm)
  have hbase : ((d * prefixDen idx k : ℕ) : ℝ) ≤ R ^ (1 + 8 * 2^L * step L k) := by
    rw [Nat.cast_mul, pow_add, pow_one]
    exact mul_le_mul hd hprefix (Nat.cast_nonneg _) hR₀
  calc
    _ ≤ R ^ step L k * (R ^ (1 + 8 * 2^L * step L k)) ^ D :=
      mul_le_mul ha (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase D)
        (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hR₀ _)
    _ = R ^ (step L k + D + 8 * (D * 2^L * step L k)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    _ ≤ _ := by
      apply pow_le_pow_right₀ hR₁
      have h := exponent_le (L := L) hD hm
      omega

theorem eval_power {R A : ℝ} {D L k : ℕ} (hR : 2 ≤ R) (hA : A ≤ R ^ step L k)
    (hD : 0 < D) (hm : 0 < step L k) :
    A * (R ^ (2 * step L k)) ^ (D * 2^L) * R^D ≤ R^(4 * (D * 2^L * step L k)) := by
  have hR₁ : 1 ≤ R := le_trans one_le_two hR
  have hR₀ : 0 ≤ R := zero_le_one.trans hR₁
  calc
    _ ≤ R ^ step L k * (R ^ (2 * step L k)) ^ (D * 2^L) * R^D :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hA (pow_nonneg (pow_nonneg hR₀ _) _)) (pow_nonneg hR₀ _)
    _ = R ^ (step L k + 2 * (D * 2^L * step L k) + D) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring
    _ ≤ _ := by
      apply pow_le_pow_right₀ hR₁
      have h := exponent_le (L := L) hD hm
      omega

end Kepler.Fib

end ArchivoKeplerPowerBudget

-- Kepler/EvalBound.lean
section ArchivoKeplerEvalBound

/-! # Cota uniforme de la evaluación en los encajes complejos -/


namespace Kepler.Fib

/-- Una constante para todos los conjugados del auxiliar. Se puede tomar
uno más la suma de las normas de los coeficientes en todos los encajes. -/
theorem eval_conjugates {K : Type} [Field K] [NumberField K] {m D : ℕ}
    (P : Fin m → Fin (D + 1) → K) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (σ : K →ₐ[ℚ] ℂ) (x y : K) (X Y : ℝ),
      1 ≤ X → 1 ≤ Y → ‖σ x‖ ≤ X → ‖σ y‖ ≤ Y →
      ‖σ (∑ i, ∑ j, P i j * x ^ i.val * y ^ j.val)‖ ≤ A * X ^ m * Y ^ D := by
  classical
  let mass (σ : K →ₐ[ℚ] ℂ) : ℝ := ∑ i, ∑ j, ‖σ (P i j)‖
  have hmass (σ : K →ₐ[ℚ] ℂ) : 0 ≤ mass σ :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨1 + ∑ τ, mass τ, le_add_of_nonneg_right (Finset.sum_nonneg fun τ _ ↦ hmass τ), ?_⟩
  intro σ x y X Y hX hY hx hy
  have X₀ := zero_le_one.trans hX
  have Y₀ := zero_le_one.trans hY
  have hA : mass σ ≤ 1 + ∑ τ, mass τ :=
    (Finset.single_le_sum (f := mass) (fun τ _ ↦ hmass τ) (Finset.mem_univ σ)).trans
      (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ mass σ * X ^ m * Y ^ D := by
      simp only [map_sum, map_mul, map_pow, mass, Finset.sum_mul]
      refine norm_sum_le_of_le _ fun i _ ↦ norm_sum_le_of_le _ fun j _ ↦ ?_
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      have hxi : ‖σ x‖ ^ i.val ≤ X ^ m :=
        (pow_le_pow_left₀ (norm_nonneg _) hx _).trans (pow_le_pow_right₀ hX i.isLt.le)
      have hyj : ‖σ y‖ ^ j.val ≤ Y ^ D :=
        (pow_le_pow_left₀ (norm_nonneg _) hy _).trans (pow_le_pow_right₀ hY j.is_le)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hxi (norm_nonneg _)) hyj
        (pow_nonneg (norm_nonneg _) _) (mul_nonneg (norm_nonneg _) (pow_nonneg X₀ _))
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA (pow_nonneg X₀ _)) (pow_nonneg Y₀ _)

end Kepler.Fib

end ArchivoKeplerEvalBound

-- Kepler/NormBudget.lean
section ArchivoKeplerNormBudget

/-!
# Separación en un cuerpo fijo

Fijamos R y d antes de elegir D y la longitud de la ventana.
El denominador de P es fijo después de elegir P. El factor variable del
prefijo se controla por separado. En esta ruta no se usan alturas.
-/


open Filter
namespace Kepler.Fib
noncomputable section

/-- Separación para un valor z al que un multiplicador natural vuelve entero.
Las cotas de los conjugados de z se dan antes de aplicar el multiplicador. -/
theorem norm_split {K : Subfield ℝ} [NumberField K] {z : K} {M : ℕ}
    (hM : 0 < M) (hi : IsIntegral ℤ ((M : K) * z)) (hz : z ≠ 0)
    {R : ℝ} (hR : 1 ≤ R) (n : ℕ)
    (hm : (M : ℝ) ≤ R ^ (10 * n))
    (hc : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ z‖ ≤ R ^ (4 * n)) :
    1 ≤ |(z : ℝ)| * R^((10 + 14 * Module.finrank ℚ K)*n) := by
  have hx : (M : K) * z ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne') hz
  have hs (σ : K →ₐ[ℚ] ℂ) : ‖σ ((M : K) * z)‖ ≤ R^(14*n) := by
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast,
      show 14*n = 10*n + 4*n by omega, pow_add]
    exact mul_le_mul hm (hc σ) (norm_nonneg _) (zero_le_one.trans (one_le_pow₀ hR))
  have hh := liouville_norm ((M : K) * z) hi hx (one_le_pow₀ hR) hs
  have hcast : (((M : K) * z : K) : ℝ) = (M : ℝ) * (z : ℝ) := by
    change K.subtype ((M : K) * z) = _
    rw [map_mul, map_natCast]
    rfl
  rw [hcast, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at hh
  refine hh.trans ?_
  calc
    _ ≤ R ^ (10*n) * |(z : ℝ)| * (R ^ (14*n)) ^ Module.finrank ℚ K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (abs_nonneg _))
        (zero_le_one.trans (one_le_pow₀ (one_le_pow₀ hR)))
    _ = _ := by
      rw [mul_comm _ |(z : ℝ)|, mul_assoc, ← pow_mul, ← pow_add]
      congr 2
      ring

/-- Tras multiplicar el auxiliar por la potencia del denominador del prefijo,
un único entero q * d^D sirve para todos los índices de la sucesión. -/
theorem fixed_denominator {K : Subfield ℝ} [NumberField K] (s w a : K) (ha : (a : ℝ) = t)
    {d : ℕ} (hd : ∀ k : ℕ, IsIntegral ℤ (((d * prefixDen idx k : ℕ) : K) * tailK s w k))
    {D m : ℕ} (P : Fin m → Fin (D+1) → K) :
    ∃ q : ℕ, 0 < q ∧ ∀ k r : ℕ,
      IsIntegral ℤ (((q * d^D : ℕ) : K) *
        ((prefixDen idx k : K)^D * evalAux P (a^r) (tailK s w k))) := by
  obtain ⟨q,hq,hqP⟩ := clear_finite (fun ij : Fin m × Fin (D+1) => P ij.1 ij.2)
  refine ⟨q,hq,fun k r => ?_⟩
  have hi := clear_eval P (fun i j => hqP (i,j)) ((t_integral a ha).pow r) (hd k)
  simp only [Nat.cast_mul, Nat.cast_pow, mul_pow, mul_assoc] at hi ⊢
  exact hi

/-- The exponent budget is linear in D, uniformly in the chosen polynomial
and window length. The threshold in k is allowed to depend on both. -/
theorem norm_budget {K : Subfield ℝ} [NumberField K] (s w a : K) (ha : (a : ℝ) = t) :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ D : ℕ, 0 < D → ∀ L : ℕ,
      ∀ P : Fin (D*2^L) → Fin (D+1) → K, ∀ᶠ k in atTop,
      let z := evalAux P (a ^ (2 * step L k)) (tailK s w k)
      z ≠ 0 → 1 ≤ |(z : ℝ)| *
        R^((10 + 14 * Module.finrank ℚ K) * (D * 2^L * step L k)) := by
  obtain ⟨d, hd, hden⟩ := tail_clear s w
  obtain ⟨C, _, hC⟩ := tail_conjugates s w a
  let R := max (max 2 (d : ℝ)) C
  have hR : 2 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hdr : (d : ℝ) ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hcr : C ≤ R := le_max_right _ _
  have hR1 : 1 < R := one_lt_two.trans_le hR
  refine ⟨R,hR,?_⟩
  intro D hD L P
  obtain ⟨q,hq,hfixed⟩ := fixed_denominator s w a ha hden P
  obtain ⟨A,_,hA⟩ := eval_conjugates P
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt (max (q : ℝ) A) hR1
  filter_upwards [tendsto_atTop.mp (step_tendsto L) (b+1)] with k hk
  have hm : 0 < step L k := by omega
  have hbig := hb.le.trans (pow_le_pow_right₀ hR1.le (show b ≤ step L k by omega))
  let d' := d * prefixDen idx k
  have hd' : 0 < d' := Nat.mul_pos hd (prefixDen_pos
    (fun j => Nat.lt_of_lt_of_le (by decide) (idx_ge_two j)) k)
  let M := q * d'^D
  have hM : 0 < M := Nat.mul_pos hq (pow_pos hd' _)
  let x := a ^ (2 * step L k)
  let y := tailK s w k
  let z := evalAux P x y
  have hi : IsIntegral ℤ ((M : K) * z) := by
    have hi' := hfixed k (2 * step L k)
    simp only [M, d', z, x, y, Nat.cast_mul, Nat.cast_pow, mul_pow, mul_assoc] at hi' ⊢
    exact hi'
  have hcost : (M : ℝ) ≤ R^(10 * (D * 2^L * step L k)) := by
    rw [show M = q * d'^D by rfl, Nat.cast_mul, Nat.cast_pow]
    exact denom_power hR hdr ((le_max_left _ _).trans hbig) hD hm
  have hσ (σ : K →ₐ[ℚ] ℂ) : ‖σ z‖ ≤ R^(4 * (D * 2^L * step L k)) := by
    have hx : ‖σ x‖ ≤ R ^ (2 * step L k) := by
      unfold x
      rw [map_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((hC σ k).2.trans hcr) _
    exact (hA σ x y _ _ (one_le_pow₀ hR1.le) hR1.le hx ((hC σ k).1.trans hcr)).trans
      (eval_power hR ((le_max_right _ _).trans hbig) hD hm)
  exact fun hz => norm_split hM hi hz hR1.le _ hcost hσ

/-- Select the degree before the window, so quadratic vanishing beats the
linear cost of the field norm for all sufficiently large indices. -/
theorem norm_gap {K : Subfield ℝ} [NumberField K] (s w a : K) (ha : (a : ℝ) = t) :
    ∃ D : ℕ, 0 < D ∧ ∀ L : ℕ, ∀ P : Fin (D*2^L) → Fin (D+1) → K,
      ∀ᶠ k in atTop, let z := evalAux P (a ^ (2 * step L k)) (tailK s w k)
      z ≠ 0 → (t ^ step L k) ^ (D^2*2^L) < |(z : ℝ)| := by
  obtain ⟨R,hR,hbudget⟩ := norm_budget s w a ha
  let c := 10 + 14 * Module.finrank ℚ K
  have ht := (one_lt_inv₀ t_pos).mpr t_lt_one
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt R ht
  let D := p * c + 1
  have hD : 0 < D := Nat.succ_pos _
  refine ⟨D,hD,?_⟩
  intro L P
  filter_upwards [hbudget D hD L P, tendsto_atTop.mp (step_tendsto L) 1] with k h hk
  let n := D * 2^L * step L k
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos hD (Nat.two_pow_pos L)) hk
  have hlt : R^(c*n) < (t⁻¹)^(step L k * (D^2*2^L)) := by
    calc
      _ ≤ ((t⁻¹)^p)^(c*n) :=
        pow_le_pow_left₀ (zero_le_two.trans hR) hp.le _
      _ < (t⁻¹)^(D*n) := by
        rw [← pow_mul, ← Nat.mul_assoc]
        exact pow_lt_pow_right₀ ht (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hn)
      _ = _ := by unfold n; congr 1; ring
  let z := evalAux P (a ^ (2 * step L k)) (tailK s w k)
  intro _ hz
  have hpos : 0 < |(z : ℝ)| := abs_pos.mpr (fun he => hz (Subtype.ext he))
  have hl : 1 < |(z : ℝ)| * (t⁻¹)^(step L k * (D^2*2^L)) :=
    lt_of_le_of_lt (h hz) (mul_lt_mul_of_pos_left hlt hpos)
  rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos t_pos _), one_mul, pow_mul] at hl
  exact hl

end
end Kepler.Fib

end ArchivoKeplerNormBudget

-- V2/Plan.lean
section ArchivoV2Plan

/-!
# Reducción por la norma y enunciado de las ventanas móviles

Se mantiene la proposición del plano de trabajo original. En esta versión
`Kepler.Moving.ventanas_moviles` proporciona su demostración y
`Kepler.Moving.fibonacci_noninteger_ratio` enuncia la conclusión general.
El argumento por la norma de este módulo se usa sin cambiar sus hipótesis.
-/


open Filter Topology Kepler.Fib

namespace Kepler.Plan

/-- Cola de la sucesión u después de retirar sus primeros k términos,
normalizada por w, que en la aplicación es la raíz cuadrada de cinco. -/
noncomputable def cola {E : Type} [Field E] (u : ℕ → ℕ) (s w : E) (k : ℕ) : E :=
  (s - ∑ i ∈ Finset.range k, 1 / (Nat.fib (u i) : E)) / w

/-- Un mismo d sirve para todas las ventanas, incluso antes de elegir el grado D. -/
theorem denominador_fijo {E : Type} [Field E] [NumberField E]
    {u : ℕ → ℕ} (hu : ∀ i, 0 < u i) (s w : E) :
    ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ,
      IsIntegral ℤ (((d * prefixDen u k : ℕ) : E) * cola u s w k) := by
  obtain ⟨d, hd, h⟩ := clear_finite (fun i : Bool => if i then s / w else w⁻¹)
  have hs : IsIntegral ℤ ((d : E) * (s / w)) := h true
  have hw : IsIntegral ℤ ((d : E) * w⁻¹) := h false
  refine ⟨d, hd, fun k => ?_⟩
  have heq : (((d * prefixDen u k : ℕ) : E) * cola u s w k) =
      ((d : E) * (s / w)) * (prefixDen u k : E) -
      ((d : E) * w⁻¹) * (prefixNum u k : E) := by
    rw [← prefixDen_clear (K := E) hu k, Nat.cast_mul, cola]
    simp only [div_eq_mul_inv]
    ring
  rw [heq]
  exact (hs.mul (isIntegral_natCast _)).sub (hw.mul (isIntegral_natCast _))

/-- La masa de los índices anteriores está acotada por un múltiplo fijo
del índice actual, también cuando el crecimiento geométrico es solo asintótico. -/
theorem masa_prefijo {u : ℕ → ℕ} (hu : ∀ i, 0 < u i) {r : ℝ} (hr : 1 < r)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 r)) :
    ∃ C : ℕ, ∀ k : ℕ, (∑ i ∈ Finset.range k, u i) ≤ C * u k := by
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds hsr))
  obtain ⟨c,hc⟩ := exists_nat_gt (1 / (s - 1))
  let C := c + ∑ i ∈ Finset.range k₀, u i
  have hC : 1 ≤ (C : ℝ) * (s - 1) := by
    apply (div_le_iff₀ (sub_pos.mpr hs)).mp
    exact hc.le.trans (by exact_mod_cast (show c ≤ C by unfold C; omega))
  have init (k : ℕ) (hk : k ≤ k₀) : (∑ i ∈ Finset.range k, u i) ≤ C * u k := by
    have he : (∑ i ∈ Finset.range k, u i) ≤ ∑ i ∈ Finset.range k₀, u i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hk)
    exact he.trans ((Nat.le_add_left _ c).trans (Nat.le_mul_of_pos_right C (hu k)))
  refine ⟨C, fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < k₀
    · exact init _ hk
    have hpos : (0:ℝ) < u k := by exact_mod_cast hu k
    have hstep := (lt_div_iff₀ hpos).mp (hk₀ k (le_of_not_gt hk))
    have he : (C : ℝ) * u k + u k ≤ C * (u (k + 1) : ℝ) := by
      have hj := mul_le_mul_of_nonneg_right hC hpos.le
      have hl := mul_le_mul_of_nonneg_left hstep.le (Nat.cast_nonneg (α := ℝ) C)
      nlinarith only [hj,hl]
    rw [Finset.sum_range_succ]
    exact (Nat.add_le_add_right ih _).trans (by exact_mod_cast he)

theorem costo_prefijo {u : ℕ → ℕ} (hu : ∀ i, 0 < u i) {r : ℝ} (hr : 1 < r)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 r)) (d : ℕ) :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ k D : ℕ,
      ((d * prefixDen u k : ℕ) : ℝ) ^ D ≤ R ^ (D * u k) := by
  obtain ⟨C,hC⟩ := masa_prefijo hu hr hlim
  let R := max 2 (d : ℝ) * 2 ^ C
  have hR : 2 ≤ R := (le_max_left (2 : ℝ) (d : ℝ)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two))
  refine ⟨R,hR,fun k D => ?_⟩
  have hd : (d : ℝ) ≤ max 2 (d : ℝ) ^ (u k) := by
    exact (le_max_right _ _).trans
      (le_self_pow₀ (one_le_two.trans (le_max_left _ _)) (hu k).ne')
  have hp : (prefixDen u k : ℝ) ≤ ((2:ℝ) ^ C) ^ (u k) := by
    rw [← pow_mul]
    exact_mod_cast (prefixDen_le u k).trans (Nat.pow_le_pow_right (by decide) (hC k))
  rw [Nat.mul_comm D, pow_mul, Nat.cast_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [show R = max 2 (d : ℝ) * 2 ^ C by rfl, mul_pow]
  exact mul_le_mul hd hp (by positivity) (by positivity)

/-- Los conjugados de la cola están uniformemente acotados. -/
theorem conjugados_cola {E : Type} [Field E] [NumberField E]
    {u : ℕ → ℕ} (hu : StrictMono u) (s w : E) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ : E →ₐ[ℚ] ℂ) (k : ℕ), ‖σ (cola u s w k)‖ ≤ C := by
  let S := ∑' i, 1 / (Nat.fib (u i) : ℝ)
  let B (σ : E →ₐ[ℚ] ℂ) := (‖σ s‖ + S) * ‖σ (w⁻¹)‖
  obtain ⟨b, hb⟩ := Finite.bddAbove_range B
  refine ⟨max 1 b, le_max_left _ _, fun σ k => ?_⟩
  have hB : B σ ≤ max 1 b := (hb (Set.mem_range_self σ)).trans (le_max_right _ _)
  have hp : ‖σ (∑ i ∈ Finset.range k, 1 / (Nat.fib (u i) : E))‖ ≤ S := by
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    simp only [map_div₀, map_natCast, map_one, norm_div, norm_one, Complex.norm_natCast]
    exact (series_summable hu).sum_le_tsum _ (fun i _ => by positivity)
  rw [cola, div_eq_mul_inv, map_mul, norm_mul, map_sub]
  exact (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add_right hp _))
    (norm_nonneg _)).trans hB

/-- Después de evaluar la primera variable del auxiliar en un entero algebraico,
solo se necesita un polinomio en la cola. -/
theorem cota_evaluacion {E : Type} [Field E] [NumberField E]
    {D n : ℕ} (hn : D ≤ n) (P : Fin (D + 1) → E) (y : E) (σ : E →ₐ[ℚ] ℂ)
    {R : ℝ} (hR : 1 ≤ R) (hy : ‖σ y‖ ≤ R) (hp : ∑ j, ‖σ (P j)‖ ≤ R ^ n) :
    ‖σ (∑ j, P j * y ^ j.val)‖ ≤ R ^ (4 * n) := by
  rw [map_sum]
  calc
    _ ≤ ∑ j, ‖σ (P j)‖ * R ^ n := by
      apply norm_sum_le_of_le
      intro j _
      rw [map_mul, map_pow, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (norm_nonneg _) hy _).trans
          (pow_le_pow_right₀ hR (j.is_le.trans hn))) (norm_nonneg _)
    _ ≤ R ^ n * R ^ n := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hp (pow_nonneg (zero_le_one.trans hR) _)
    _ ≤ _ := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hR (by omega)

/-- Condición probada en V2.Main. No se presupone que la suma pertenezca al cuerpo E.
Los coeficientes en la variable de la cola incluyen la evaluación de X.
La constante A se elige antes del grado y de la ventana. -/
def VentanasMoviles : Prop :=
  ∀ (u : ℕ → ℕ), StrictMono u → (∀ i, 0 < u i) →
  ∀ a b : ℕ, b < a → 2 ≤ b → a.Coprime b →
  Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)) →
  ∀ (E : Subfield ℝ) [NumberField E], t ∈ E →
  ∃ A : ℝ, 2 ≤ A ∧ ∀ D : ℕ, 0 < D →
  ∃ (k : ℕ) (P : Fin (D + 1) → E),
    (∀ j, IsIntegral ℤ (P j)) ∧
    (∀ σ : E →ₐ[ℚ] ℂ, ∑ j, ‖σ (P j)‖ ≤ A ^ (D * u k)) ∧
    let y := cola u (∑' i, 1 / (Nat.fib (u i) : ℝ)) (Real.sqrt 5) k
    let z := ∑ j, (P j : ℝ) * y ^ j.val
    0 < |z| ∧ |z| ≤ t ^ (D ^ 2 * u k)

/-- Reducción condicional del caso racional no entero por la norma del cuerpo. -/
theorem trascendencia_condicional (ventanas : VentanasMoviles)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (a b : ℕ) (hab : b < a) (hb : 2 ≤ b) (hcop : a.Coprime b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b))) :
    Transcendental ℚ (∑' k, 1 / (Nat.fib (u k) : ℝ)) := by
  intro halg
  let S := ∑' k, 1 / (Nat.fib (u k) : ℝ)
  obtain ⟨E, hE, hs, hw, htE⟩ := field_of_sum S halg
  let _ : NumberField E := hE
  let s : E := ⟨S, hs⟩
  let w : E := ⟨Real.sqrt 5, hw⟩
  obtain ⟨d, hd, hden⟩ := denominador_fijo hu s w
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hr : 1 < (a : ℝ) / b := by
    rw [one_lt_div hb']
    exact_mod_cast hab
  obtain ⟨A,hA,hwin⟩ := ventanas u hmono hu a b hab hb hcop hlim E htE
  obtain ⟨B,hB,hcost⟩ := costo_prefijo hu hr hlim d
  obtain ⟨C,_,hconj⟩ := conjugados_cola hmono s w
  let R := max A (max B C)
  have hAR : A ≤ R := le_max_left _ _
  have hBR : B ≤ R := (le_max_left _ C).trans (le_max_right _ _)
  have hCR : C ≤ R := (le_max_right B _).trans (le_max_right _ _)
  have hR := hA.trans hAR
  have hR₁ := one_le_two.trans hR
  -- El mismo criterio de elección de grado que en norm_gap.
  let c := 10 + 14 * Module.finrank ℚ E
  have ht := (one_lt_inv₀ t_pos).mpr t_lt_one
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt R ht
  let D := p * c + 1
  have hD : 0 < D := Nat.succ_pos _
  obtain ⟨k,P,hP,hcoeff,hreal⟩ := hwin D hD
  let y := cola u s w k
  let z : E := ∑ j, P j * y ^ j.val
  let M := (d * prefixDen u k) ^ D
  have hzreal : (z : ℝ) = ∑ j, (P j : ℝ) *
      (cola u S (Real.sqrt 5) k) ^ j.val := by
    change E.subtype (∑ j, P j * y ^ j.val) = _
    simp only [y, cola, map_sum, map_mul, map_pow, map_div₀, map_sub, map_one, map_natCast]
    rfl
  have hz : 0 < |(z : ℝ)| := by rw [hzreal]; exact hreal.1
  have hsmall : |(z : ℝ)| ≤ t ^ (D ^ 2 * u k) := by rw [hzreal]; exact hreal.2
  have hM : 0 < M := pow_pos (Nat.mul_pos hd (prefixDen_pos hu k)) _
  have hi : IsIntegral ℤ ((M : E) * z) := by
    have hi' := clear_eval (fun (_ : Fin 1) j => P j)
      (a := 1) (fun _ j => by simpa using hP j)
      (isIntegral_one (R := ℤ) (B := E)) (hden k)
    simp only [evalAux, Fin.sum_univ_one, one_pow, mul_one, Nat.cast_one, one_mul] at hi'
    unfold M
    rw [Nat.cast_pow]
    exact hi'
  have hnz : z ≠ 0 := fun h => (abs_pos.mp hz) (congrArg (fun v : E => (v : ℝ)) h)
  let n := D * u k
  have hn : 0 < n := Nat.mul_pos hD (hu k)
  have hm : (M : ℝ) ≤ R ^ (10 * n) := by
    unfold M
    rw [Nat.cast_pow]
    exact (hcost k D).trans ((pow_le_pow_left₀ (zero_le_two.trans hB) hBR n).trans
      (pow_le_pow_right₀ hR₁ (by omega)))
  have hσ (σ : E →ₐ[ℚ] ℂ) : ‖σ z‖ ≤ R ^ (4 * n) :=
    cota_evaluacion (Nat.le_mul_of_pos_right D (hu k)) P y σ hR₁
      ((hconj σ k).trans hCR)
      ((hcoeff σ).trans (pow_le_pow_left₀ (zero_le_two.trans hA) hAR n))
  have hlo := norm_split hM hi hnz (one_le_two.trans hR) n hm hσ
  have hlt : R ^ (c * n) < (t⁻¹) ^ (D ^ 2 * u k) := by
    calc
      _ ≤ ((t⁻¹) ^ p) ^ (c * n) := pow_le_pow_left₀ (zero_le_two.trans hR) hp.le _
      _ < (t⁻¹) ^ (D * n) := by
        rw [← pow_mul, ← Nat.mul_assoc]
        exact pow_lt_pow_right₀ ht (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hn)
      _ = _ := by rw [pow_two D, Nat.mul_assoc D D]
  have hl : 1 < |(z : ℝ)| * (t⁻¹) ^ (D ^ 2 * u k) :=
    lt_of_le_of_lt hlo (mul_lt_mul_of_pos_left hlt hz)
  rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos t_pos _), one_mul] at hl
  exact (not_lt.mpr hsmall) hl

end Kepler.Plan

end ArchivoV2Plan

-- V2/Base.lean
section ArchivoV2Base

/-! The real ultrapower, its quotient map and the subexponential bound. -/


open Filter
namespace Kepler.Moving
noncomputable section

abbrev F : Filter ℕ := (hyperfilter ℕ : Filter ℕ)
abbrev H := Germ (hyperfilter ℕ : Filter ℕ) ℝ

def mk : (ℕ → ℝ) →+* H where
  toFun f := (f : Germ (hyperfilter ℕ : Filter ℕ) ℝ)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def eg (u : ℕ → ℕ) (a : ℝ) : H := mk (fun k => Real.exp (a * (u k : ℝ)))

def Slow (u : ℕ → ℕ) (x : H) : Prop := ∀ ε : ℝ, 0 < ε → |x| ≤ eg u ε

end
end Kepler.Moving

end ArchivoV2Base

-- V2/Slow.lean
section ArchivoV2Slow

/-! Subexponential germs and a strict comparison with the Binet scale. -/


open Filter Kepler.Fib
namespace Kepler.Moving

theorem eventually_hyper {p : ℕ → Prop} (hp : ∀ᶠ k in atTop, p k) :
    ∀ᶠ k in F, p k :=
  hp.filter_mono (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)

theorem const_le_exp (u : ℕ → ℕ) (hu : StrictMono u) (c : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ k in F, c ≤ Real.exp (ε * (u k : ℝ)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (c / ε)
  apply eventually_hyper
  filter_upwards [tendsto_atTop.mp hu.tendsto_atTop N] with k hk
  have h : c / ε ≤ (u k : ℝ) := hN.le.trans (Nat.cast_le.mpr hk)
  have hc : c ≤ ε * (u k : ℝ) := (div_le_iff₀' hε).mp h
  exact (hc.trans (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)

theorem slow_const (u : ℕ → ℕ) (hu : StrictMono u) (c : ℝ) :
    Slow u (mk fun _ => c) := by
  intro ε hε
  apply abs_le.mpr
  constructor
  · apply neg_le.mp
    exact Germ.coe_le.mpr (const_le_exp u hu (-c) hε)
  · exact Germ.coe_le.mpr (const_le_exp u hu c hε)

theorem slow_of_abs_le_const (u : ℕ → ℕ) (hu : StrictMono u) {x : H} {c : ℝ}
    (h : |x| ≤ mk (fun _ => c)) : Slow u x := by
  intro ε hε
  exact h.trans (Germ.coe_le.mpr (const_le_exp u hu c hε))

theorem slow_neg {u : ℕ → ℕ} {x : H} (hx : Slow u x) : Slow u (-x) := by
  intro ε hε
  rw [abs_neg]
  exact hx ε hε

theorem slow_add {u : ℕ → ℕ} (hu : StrictMono u) {x y : H} (hx : Slow u x) (hy : Slow u y) :
    Slow u (x + y) := by
  intro ε hε
  have hp := half_pos hε
  refine (abs_add_le x y).trans ((add_le_add (hx _ hp) (hy _ hp)).trans ?_)
  change mk (fun k => Real.exp (ε / 2 * (u k : ℝ)) + Real.exp (ε / 2 * (u k : ℝ))) ≤ eg u ε
  apply Germ.coe_le.mpr
  filter_upwards [const_le_exp u hu 2 hp] with k hk
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

theorem slow_mul {u : ℕ → ℕ} {x y : H} (hx : Slow u x) (hy : Slow u y) :
    Slow u (x * y) := by
  intro ε hε
  have hp := half_pos hε
  rw [abs_mul]
  refine (mul_le_mul (hx _ hp) (hy _ hp) (abs_nonneg _)
    ((abs_nonneg _).trans (hx _ hp))).trans_eq ?_
  change mk (fun k => Real.exp (ε / 2 * (u k : ℝ)) * Real.exp (ε / 2 * (u k : ℝ))) = eg u ε
  apply congrArg mk
  funext k
  rw [← Real.exp_add]
  congr 1
  ring

/-- Germs bounded by every positive exponential in the increasing sequence u. -/
noncomputable def S (u : ℕ → ℕ) (hu : StrictMono u) : Subring H where
  carrier := {x | Slow u x}
  one_mem' := slow_const u hu 1
  zero_mem' := slow_const u hu 0
  add_mem' := slow_add hu
  mul_mem' := slow_mul
  neg_mem' := slow_neg

theorem mem_iff {u : ℕ → ℕ} {hu : StrictMono u} {x : H} : x ∈ S u hu ↔ Slow u x := Iff.rfl

/-- Every fixed denominator preserves exponential decay, even after a slow multiplier. -/
theorem tiny (u : ℕ → ℕ) (hu : StrictMono u) (d : ℕ) (hd : 0 < d) :
    ∀ x : H, x ∈ S u hu → |(mk fun k => t ^ (u k / d)) * x| < 1 := by
  intro x hx
  have hl := Real.log_neg t_pos t_lt_one
  have hd' : 0 < (2 : ℝ) * d := by positivity
  let ε := -Real.log t / (2 * d)
  have he : 0 < ε := div_pos (neg_pos.mpr hl) hd'
  have ht : 0 ≤ (mk fun k => t ^ (u k / d)) :=
    Germ.coe_le.mpr (Eventually.of_forall fun _ => pow_nonneg t_pos.le _)
  rw [abs_mul, abs_of_nonneg ht]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((mem_iff.mp hx) _ he) ht) ?_
  change mk (fun k => t ^ (u k / d) * Real.exp (ε * (u k : ℝ))) < mk (fun _ => 1)
  apply Germ.coe_lt.mpr
  apply eventually_hyper
  filter_upwards [tendsto_atTop.mp hu.tendsto_atTop d] with k hk
  change t ^ (u k / d) * Real.exp (ε * (u k : ℝ)) < 1
  have hfloor : u k < 2 * d * (u k / d) := by
    have h1 : 1 ≤ u k / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hk)
    have h2 := Nat.mul_le_mul_left d h1
    have h3 := Nat.lt_mul_div_succ (u k) hd
    nlinarith only [h2,h3]
  have hcast : (u k : ℝ) < 2 * (d : ℝ) * (↑(u k / d) : ℝ) := by exact_mod_cast hfloor
  have hε : ε * (u k : ℝ) < -Real.log t * (↑(u k / d) : ℝ) := by
    rw [show ε = -Real.log t / (2 * d) by rfl, div_mul_eq_mul_div, div_lt_iff₀ hd']
    convert mul_lt_mul_of_pos_left hcast (neg_pos.mpr hl) using 1
    ring
  rw [← Real.exp_log t_pos, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_lt_one_iff]
  linarith only [hε]

end Kepler.Moving

end ArchivoV2Slow

-- V2/Integral.lean
section ArchivoV2Integral

/-!
# Enteros algebraicos con conjugados de crecimiento subexponencial

Una única cota exponencial, válida simultáneamente en todas las inmersiones
del cuerpo fijo, permite aplicar la norma en cada índice. El inverso puede
dejar de tener representantes enteros, pero conserva el crecimiento lento.
-/


open Filter
namespace Kepler.Moving
noncomputable section

/-- Subanillo de las clases con representantes enteros algebraicos
cuyos conjugados tienen crecimiento subexponencial en la escala de u. -/
def R (u : ℕ → ℕ) (hu : StrictMono u) (E : Subfield ℝ) [NumberField E] : Subring H where
  carrier := {x | ∃ v : ℕ → E, x = mk (fun k => (v k : ℝ)) ∧
    (∀ k, IsIntegral ℤ (v k)) ∧ ∀ σ : E →ₐ[ℚ] ℂ, Slow u (mk fun k => ‖σ (v k)‖)}
  zero_mem' := by
    refine ⟨fun _ => 0, rfl, fun _ => isIntegral_zero, fun σ => ?_⟩
    simp only [map_zero, norm_zero]
    exact slow_const u hu 0
  one_mem' := by
    refine ⟨fun _ => 1, rfl, fun _ => isIntegral_one, fun σ => ?_⟩
    simp only [map_one, norm_one]
    exact slow_const u hu 1
  neg_mem' := by
    rintro _ ⟨v, rfl, hi, hv⟩
    refine ⟨fun k => -v k, rfl, fun k => (hi k).neg, fun σ => ?_⟩
    simp only [map_neg, norm_neg]
    exact hv σ
  mul_mem' := by
    rintro _ _ ⟨v, rfl, hi, hv⟩ ⟨w, rfl, hj, hw⟩
    refine ⟨fun k => v k * w k, rfl, fun k => (hi k).mul (hj k), fun σ => ?_⟩
    simp only [map_mul, norm_mul]
    exact slow_mul (hv σ) (hw σ)
  add_mem' := by
    rintro _ _ ⟨v, rfl, hi, hv⟩ ⟨w, rfl, hj, hw⟩
    refine ⟨fun k => v k + w k, rfl, fun k => (hi k).add (hj k), fun σ ε hε => ?_⟩
    refine le_trans ?_ (slow_add hu (hv σ) (hw σ) ε hε)
    change ∀ᶠ k in F, |‖σ (v k + w k)‖| ≤ |‖σ (v k)‖ + ‖σ (w k)‖|
    apply Eventually.of_forall
    intro k
    rw [map_add, abs_of_nonneg (norm_nonneg _)]
    exact (norm_add_le _ _).trans (le_abs_self _)

theorem mem_R_iff {u : ℕ → ℕ} {hu : StrictMono u} {E : Subfield ℝ} [NumberField E]
    {x : H} : x ∈ R u hu E ↔ ∃ v : ℕ → E, x = mk (fun k => (v k : ℝ)) ∧
      (∀ k, IsIntegral ℤ (v k)) ∧ ∀ σ : E →ₐ[ℚ] ℂ, Slow u (mk fun k => ‖σ (v k)‖) :=
  Iff.rfl

/-- La inmersión real elegida es una de las que controla la definición. -/
theorem R_le_S (u : ℕ → ℕ) (hu : StrictMono u) (E : Subfield ℝ) [NumberField E] :
    R u hu E ≤ S u hu := by
  rintro x hx
  obtain ⟨v, rfl, _, hv⟩ := mem_R_iff.mp hx
  let ι : E →ₐ[ℚ] ℂ := (Complex.ofRealHom.comp E.subtype).toRatAlgHom
  have hι : (fun k => ‖ι (v k)‖) = (fun k => |(v k : ℝ)|) := by
    funext k
    change ‖((v k : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs]
  apply mem_iff.mpr
  intro ε hε
  have hh := hv ι ε hε
  rw [hι] at hh
  exact (le_abs_self _).trans hh

/-- La norma impide que los representantes no nulos sean
exponencialmente pequeños en la inmersión real. -/
theorem inv_mem_S {u : ℕ → ℕ} {hu : StrictMono u} {E : Subfield ℝ} [NumberField E]
    {x : H} (hx : x ∈ R u hu E) (_h : x ≠ 0) : x⁻¹ ∈ S u hu := by
  obtain ⟨v, rfl, hi, hv⟩ := mem_R_iff.mp hx
  apply mem_iff.mpr
  intro ε hε
  let d := Module.finrank ℚ E
  have hd : 0 < (d : ℝ) := by exact_mod_cast (Module.finrank_pos : 0 < d)
  let δ := ε / d
  have hδ : 0 < δ := div_pos hε hd
  have hall : ∀ᶠ k in F, ∀ σ : E →ₐ[ℚ] ℂ, ‖σ (v k)‖ ≤ Real.exp (δ * (u k : ℝ)) := by
    apply eventually_all.mpr
    intro σ
    exact (le_abs_self _).trans (hv σ δ hδ)
  change ∀ᶠ k in F, |(v k : ℝ)⁻¹| ≤ Real.exp (ε * (u k : ℝ))
  filter_upwards [hall] with k hk
  by_cases hz : v k = 0
  · simp only [hz, Subfield.coe_zero, inv_zero, abs_zero]
    exact (Real.exp_pos _).le
  have hz' : (v k : ℝ) ≠ 0 := fun h => hz (Subtype.ext h)
  rw [abs_inv, inv_le_iff_one_le_mul₀' (abs_pos.mpr hz')]
  have h1 : 1 ≤ Real.exp (δ * (u k : ℝ)) :=
    Real.one_le_exp (mul_nonneg hδ.le (Nat.cast_nonneg _))
  have hpow : Real.exp (δ * (u k : ℝ)) ^ d = Real.exp (ε * (u k : ℝ)) := by
    rw [← Real.exp_natCast_mul, ← mul_assoc, mul_div_cancel₀ _ hd.ne']
  rw [← hpow]
  exact Kepler.Fib.liouville_norm (v k) (hi k) hz h1 hk

end
end Kepler.Moving

end ArchivoV2Integral

-- V2/Bounds.lean
section ArchivoV2Bounds

/-! Uniform estimates for evaluation of the first variable and extraction of an actual index. -/


open Filter Kepler.Fib
namespace Kepler.Moving
noncomputable section

theorem mk_le_iff {f g : ℕ → ℝ} : mk f ≤ mk g ↔ ∀ᶠ k in F, f k ≤ g k :=
  Germ.coe_le

theorem mk_lt_iff {f g : ℕ → ℝ} : mk f < mk g ↔ ∀ᶠ k in F, f k < g k :=
  Germ.coe_lt

theorem mk_abs_eq (f : ℕ → ℝ) : |mk f| = mk (fun k => |f k|) := by
  rw [Germ.abs_def]
  rfl

theorem choose_length {a b : ℕ} (hab : b < a) (hb : 2 ≤ b) (D : ℕ) :
    ∃ L : ℕ, b * (D ^ 2 * (4 * b ^ L)) < a ^ (L + 1) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hr : 1 < (a : ℝ) / b := (one_lt_div hb').mpr (by exact_mod_cast hab)
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt ((D:ℝ) ^ 2 * 4) hr
  replace hL := hL.trans_le (pow_le_pow_right₀ hr.le (Nat.le_succ L))
  rw [div_pow, lt_div_iff₀ (pow_pos hb' _)] at hL
  refine ⟨L, ?_⟩
  rw [show b * (D ^ 2 * (4 * b ^ L)) = D ^ 2 * 4 * b ^ (L + 1) by rw [pow_succ]; ring]
  exact_mod_cast hL

theorem residue_gap {a b : ℕ} (hb : 2 ≤ b) (hcop : a.Coprime b) (L : ℕ) :
    ¬ b ∣ a ^ (L + 1) := by
  intro hd
  have := (hcop.pow_left (L + 1)).symm.eq_one_of_dvd hd
  omega

theorem width_le {b L D n : ℕ} (i : Fin (D * (4 * b ^ L))) :
    (n / b ^ (L + 1)) * b * i.val ≤ 4 * (D * n) := by
  calc
    _ ≤ (n / b ^ (L + 1)) * b * (D * (4 * b ^ L)) := Nat.mul_le_mul_left _ i.isLt.le
    _ = 4 * (D * ((n / b ^ (L + 1)) * b ^ (L + 1))) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))

theorem precision_le {b L D n : ℕ} (hb : 0 < b) (hd : 0 < D) (hn : b ^ (L + 1) ≤ n) :
    D ^ 2 * n + (n / b ^ (L + 1)) ≤ n / b ^ (L + 1) * (b * (D ^ 2 * (4 * b ^ L))) := by
  let d := b ^ (L + 1)
  have hd' : 0 < d := pow_pos hb _
  have hm : 1 ≤ n / d := (Nat.le_div_iff_mul_le hd').mpr (by simpa [d] using hn)
  have hmul : d ≤ n / d * d := Nat.le_mul_of_pos_left _ hm
  have ha : n ≤ 2 * (n / d * d) := by
    have := Nat.lt_div_mul_add (a := n) hd'
    omega
  have hv : n / d ≤ D ^ 2 * (n / d * d) :=
    (Nat.le_mul_of_pos_right _ hd').trans (Nat.le_mul_of_pos_left _ (pow_pos hd _))
  calc
    _ ≤ D ^ 2 * (2 * (n / d * d)) + D ^ 2 * (n / d * d) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ ha) hv
    _ = 3 * (D ^ 2 * (n / d * d)) := by ring
    _ ≤ 4 * (D ^ 2 * (n / d * d)) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by unfold d; rw [pow_succ]; ring

theorem germ_scale_pos (u : ℕ → ℕ) (d : ℕ) : 0 < mk (fun k => t ^ (u k / d)) :=
  (mk_lt_iff (f := fun _ => 0) (g := fun k => t ^ (u k / d))).mpr
    (Eventually.of_forall fun _ => pow_pos t_pos _)

theorem small_real {u : ℕ → ℕ} (hu : StrictMono u) {b D L : ℕ}
    (hb : 0 < b) (hD : 0 < D) {z : ℕ → ℝ} {v : H}
    (htiny : |mk (fun k => t ^ (u k / b ^ (L + 1))) * v| < 1)
    (hne : mk z ≠ 0)
    (he : mk z = mk (fun k => t ^ (u k / b ^ (L + 1))) ^ (b * (D ^ 2 * (4 * b ^ L))) * v) :
    ∀ᶠ k in F, 0 < |z k| ∧ |z k| ≤ t ^ (D ^ 2 * u k) := by
  let U := mk (fun k => t ^ (u k / b ^ (L + 1)))
  let T := mk (fun k => t ^ (D ^ 2 * u k))
  have hU : 0 < U := germ_scale_pos _ _
  have hpow : U ^ (b * (D ^ 2 * (4 * b ^ L))) ≤ T * U := by
    apply (mk_le_iff (f := fun k => (t ^ (u k / b ^ (L + 1))) ^ (b * (D ^ 2 * (4 * b ^ L))))
      (g := fun k => t ^ (D ^ 2 * u k) * t ^ (u k / b ^ (L + 1)))).mpr
    filter_upwards [((hu.tendsto_atTop.eventually (eventually_ge_atTop (b ^ (L + 1)))).filter_mono
      Nat.hyperfilter_le_atTop)] with k hk
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one t_pos.le t_lt_one.le (precision_le hb hD hk)
  have hT : 0 ≤ T := ((mk_lt_iff (f := fun _ => 0) (g := fun k => t ^ (D ^ 2 * u k))).mpr
    (Eventually.of_forall fun _ => pow_pos t_pos _)).le
  have hupper : |mk z| ≤ T := by
    rw [he, abs_mul, abs_of_pos (pow_pos hU _)]
    rw [abs_mul, abs_of_pos hU] at htiny
    exact (mul_le_mul_of_nonneg_right hpow (abs_nonneg v)).trans
      (by rw [mul_assoc]; exact mul_le_of_le_one_right hT htiny.le)
  have hpos := abs_pos.mpr hne
  rw [mk_abs_eq] at hpos hupper
  exact ((mk_lt_iff (f := fun _ => 0)).mp hpos).and (mk_le_iff.mp hupper)

end
end Kepler.Moving

end ArchivoV2Bounds

-- V2/Tails.lean
section ArchivoV2Tails

/-! Uniform comparison of the normalized Fibonacci terms and tails with their Binet scales. -/


open Filter Kepler.Fib
namespace Kepler.Moving
noncomputable section

def tail (u : ℕ → ℕ) (k : ℕ) : ℝ :=
  Kepler.Plan.cola u (∑' i, 1 / (Nat.fib (u i) : ℝ)) (Real.sqrt 5) k

def term (u : ℕ → ℕ) (k : ℕ) : ℝ :=
  1 / (Nat.fib (u k) : ℝ) / Real.sqrt 5

theorem tail_eq_tsum (u : ℕ → ℕ) (hu : StrictMono u) (k : ℕ) :
    tail u k = ∑' i, term u (i + k) := by
  unfold tail Kepler.Plan.cola term
  rw [← (series_summable hu).sum_add_tsum_nat_add k, add_sub_cancel_left, tsum_div_const]

theorem tail_window (u : ℕ → ℕ) (hu : StrictMono u) (k m : ℕ) :
    tail u k - ∑ j ∈ Finset.range m, term u (k + j) = tail u (k + m) := by
  have hs : Summable (fun i => term u (i + k)) :=
    ((summable_nat_add_iff k).mpr (series_summable hu)).div_const (Real.sqrt 5)
  rw [tail_eq_tsum u hu k, tail_eq_tsum u hu (k + m), ← hs.sum_add_tsum_nat_add m]
  have hs' : (∑ j ∈ Finset.range m, term u (k + j)) = ∑ j ∈ Finset.range m, term u (j + k) :=
    Finset.sum_congr rfl (fun j _ => by rw [Nat.add_comm k j])
  rw [hs', add_sub_cancel_left]
  simp only [Nat.add_assoc, Nat.add_comm m k]

/-- Binet's denominator lies between 1 − t and 2. -/
theorem term_bounds (u : ℕ → ℕ) (hp : ∀ i, 0 < u i) (k : ℕ) :
    t ^ u k / 2 ≤ term u k ∧ term u k ≤ t ^ u k / (1 - t) := by
  have hd := denom_ge (u k) (hp k)
  have hd0 := (sub_pos.mpr t_lt_one).trans_le hd
  have hs : |(-1 : ℝ) ^ u k * t ^ (2 * u k)| ≤ 1 := by
    rw [abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (pow_nonneg t_pos.le _)]
    exact pow_le_one₀ t_pos.le t_lt_one.le
  have hd2 : 1 - (-1 : ℝ) ^ u k * t ^ (2 * u k) ≤ 2 := by
    linarith only [(abs_le.mp hs).1]
  rw [term, binet_recip _ (hp k)]
  exact ⟨div_le_div_of_nonneg_left (pow_nonneg t_pos.le _) hd0 hd2,
    div_le_div_of_nonneg_left (pow_nonneg t_pos.le _) (sub_pos.mpr t_lt_one) hd⟩

theorem tail_nonneg (u : ℕ → ℕ) (hu : StrictMono u) (k : ℕ) : 0 ≤ tail u k := by
  rw [tail_eq_tsum u hu k]
  exact tsum_nonneg (fun i => by unfold term; positivity)

/-- The first nonnegative term supplies the lower bound. The upper bound sums a geometric
majorant using only strict monotonicity, with no condition on the size of the gaps. -/
theorem tail_bounds (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ i, 0 < u i) (k : ℕ) :
    t ^ u k / 2 ≤ tail u k ∧ tail u k ≤ t ^ u k * ((1 - t)⁻¹ / (1 - t)) := by
  constructor
  · have hw := tail_window u hu k 1
    simp at hw
    exact (term_bounds u hp k).1.trans (sub_nonneg.mp (hw.symm ▸ tail_nonneg u hu (k + 1)))
  · have shift (i : ℕ) : u k + i ≤ u (i + k) := by
      induction i with
      | zero => simp
      | succ i ih =>
        exact lt_of_le_of_lt ih (hu (show i + k < i.succ + k by omega))
    have hs : Summable (fun i => term u (i + k)) :=
      ((summable_nat_add_iff k).mpr (series_summable hu)).div_const (Real.sqrt 5)
    have hg := ((summable_geometric_of_lt_one t_pos.le t_lt_one).mul_left
      (t ^ u k)).div_const (1 - t)
    rw [tail_eq_tsum u hu k, ← mul_div_assoc, ← tsum_geometric_of_lt_one t_pos.le t_lt_one,
      ← tsum_mul_left, ← tsum_div_const]
    refine hs.tsum_le_tsum (fun i => ?_) hg
    rw [← pow_add]
    exact (term_bounds u hp (i + k)).2.trans (div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one t_pos.le t_lt_one.le (shift i)) (sub_pos.mpr t_lt_one).le)

/-- A uniformly bounded positive quotient bounded away from zero gives a slow unit. -/
theorem scale_bounded (u : ℕ → ℕ) (hu : StrictMono u) (f g : ℕ → ℝ) (C : ℝ)
    (hg : ∀ k, 0 < g k) (hb : ∀ k, g k / 2 ≤ f k ∧ f k ≤ g k * C) :
    ∃ h : H, h ∈ S u hu ∧ h⁻¹ ∈ S u hu ∧ h ≠ 0 ∧ mk f = mk g * h := by
  let r := fun k => f k / g k
  have rl (k : ℕ) : (2 : ℝ)⁻¹ ≤ r k := by
    apply (le_div_iff₀' (hg k)).mpr
    rw [← div_eq_mul_inv]
    exact (hb k).1
  have ru (k : ℕ) : r k ≤ C := (div_le_iff₀' (hg k)).mpr (hb k).2
  have rp (k : ℕ) : 0 < r k := (by norm_num : (0 : ℝ) < 2⁻¹).trans_le (rl k)
  have hm : 0 < mk r := Germ.coe_lt.mpr (Eventually.of_forall rp)
  refine ⟨mk r, ?_, ?_, hm.ne', ?_⟩
  · apply slow_of_abs_le_const u hu (c := C)
    rw [abs_of_pos hm]
    exact Germ.coe_le.mpr (Eventually.of_forall ru)
  · apply slow_of_abs_le_const u hu (c := 2)
    rw [abs_of_pos (inv_pos.mpr hm)]
    change mk (fun k => (r k)⁻¹) ≤ mk (fun _ => 2)
    exact Germ.coe_le.mpr (Eventually.of_forall fun k => inv_le_of_inv_le₀ (by norm_num) (rl k))
  · rw [← map_mul]
    apply congrArg mk
    funext k
    exact (mul_div_cancel₀ (f k) (hg k).ne').symm

theorem tail_scaled (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ i, 0 < u i) (j : ℕ) :
    ∃ h : H, h ∈ S u hu ∧ h⁻¹ ∈ S u hu ∧ h ≠ 0 ∧
      mk (fun k => tail u (k + j)) = (mk fun k => t ^ u (k + j)) * h :=
  scale_bounded u hu _ _ ((1 - t)⁻¹ / (1 - t)) (fun _ => pow_pos t_pos _)
    (fun k => tail_bounds u hu hp (k + j))

theorem term_scaled (u : ℕ → ℕ) (hu : StrictMono u) (hp : ∀ i, 0 < u i) (j : ℕ) :
    ∃ h : H, h ∈ S u hu ∧
      mk (fun k => term u (k + j)) = (mk fun k => t ^ u (k + j)) * h := by
  obtain ⟨h, hh, _, _, he⟩ := scale_bounded u hu (fun k => term u (k + j))
    (fun k => t ^ u (k + j)) (1 - t)⁻¹ (fun _ => pow_pos t_pos _)
    (fun k => by rw [← div_eq_mul_inv]; exact term_bounds u hp (k + j))
  exact ⟨h, hh, he⟩

end
end Kepler.Moving

end ArchivoV2Tails

-- V2/Evaluate.lean
section ArchivoV2Evaluate

/-! Specialization of an auxiliary polynomial with integral coefficients. -/


open Filter Kepler.Fib
namespace Kepler.Moving
noncomputable section

/-- The normalized power at one index, seen as an element of the fixed field. -/
def spec {E : Subfield ℝ} {m D : ℕ} (v : Fin m → Fin (D + 1) → ℕ → E)
    (a : E) (u : ℕ → ℕ) (b L k : ℕ) (j : Fin (D + 1)) : E :=
  ∑ i, v i j k * ((a ^ (u k / b ^ (L + 1))) ^ b) ^ i.val

theorem spec_integral {E : Subfield ℝ} {m D : ℕ} (v : Fin m → Fin (D + 1) → ℕ → E)
    (a : E) (u : ℕ → ℕ) (b L : ℕ) (ha : (a : ℝ) = t)
    (hv : ∀ i j k, IsIntegral ℤ (v i j k)) (k : ℕ) (j : Fin (D + 1)) :
    IsIntegral ℤ (spec v a u b L k j) := by
  unfold spec
  exact IsIntegral.sum _ (fun i _ => (hv i j k).mul ((((t_integral a ha).pow _).pow _).pow _))

theorem spec_eval {E : Subfield ℝ} {m D : ℕ} (v : Fin m → Fin (D + 1) → ℕ → E)
    (a : E) (u : ℕ → ℕ) (b L : ℕ) (ha : (a : ℝ) = t)
    (P : Fin m → Fin (D + 1) → H) (hv : ∀ i j, P i j = mk (fun k => (v i j k : ℝ))) :
    mk (fun k => ∑ j, (spec v a u b L k j : ℝ) * tail u k ^ j.val) =
      evalAux P ((mk fun k => t ^ (u k / b ^ (L + 1))) ^ b) (mk (tail u)) := by
  let Z (k : ℕ) := (t ^ (u k / b ^ (L + 1))) ^ b
  have he (k : ℕ) :
      (∑ j, (spec v a u b L k j : ℝ) * tail u k ^ j.val) =
      ∑ i, ∑ j, (v i j k : ℝ) * (Z k) ^ i.val * (tail u k) ^ j.val := by
    rw [Finset.sum_comm (s := Finset.univ (α := Fin m)) (t := Finset.univ (α := Fin (D + 1)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    change E.subtype (∑ i, v i j k * ((a ^ (u k / b ^ (L + 1))) ^ b) ^ i.val) * _ = _
    simp only [map_sum, map_mul, map_pow, Subfield.subtype_apply, ha, Finset.sum_mul, Z]
  let A (i : Fin m) (j : Fin (D + 1)) (k : ℕ) :=
    (v i j k : ℝ) * (Z k) ^ i.val * (tail u k) ^ j.val
  have hsum : (fun k => ∑ j, (spec v a u b L k j : ℝ) * tail u k ^ j.val) =
      ∑ i, ∑ j, A i j := by
    funext k
    simp only [Finset.sum_apply]
    exact he k
  rw [hsum]
  simp only [map_sum, evalAux]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => by rw [hv]; rfl)

theorem scale_mem (u : ℕ → ℕ) (hu : StrictMono u) (d : ℕ) :
    (mk fun k => t ^ (u k / d)) ∈ S u hu := by
  apply mem_iff.mpr
  refine slow_of_abs_le_const u hu (c := 1) ?_
  rw [abs_of_pos (germ_scale_pos u d)]
  exact mk_le_iff.mpr (Eventually.of_forall fun k =>
    pow_le_one₀ t_pos.le t_lt_one.le)

end
end Kepler.Moving

end ArchivoV2Evaluate

-- V2/Trunc.lean
section ArchivoV2Trunc

/-! # Truncación de una fila geométrica

El argumento usa la ecuación funcional en un solo punto.
Cada iteración aumenta en al menos una unidad el orden del resto.
-/


namespace Kepler.Moving

open Polynomial

/-- Aproximación en potencias de U ^ b con coeficientes en R.
El resto, después de dividir formalmente por U ^ (w + 1), pertenece a S. -/
theorem one_trunc {K : Type} [Field K] (R S : Subring K) (hrs : R ≤ S)
    {U c s T : K} (huS : U ∈ S) (hc : c ∈ R) (hs : s ∈ R) (hT : T ∈ S)
    {b n : ℕ} (hb : 0 < b) (hn : 0 < n)
    (eq : T = U ^ (b * n) * c + s * (U ^ (b * n) * c) ^ 2 * T) (w : ℕ) :
    ∃ f : Polynomial K, (∀ i, f.coeff i ∈ R) ∧
      ∃ z ∈ S, T - f.eval (U ^ b) = U ^ (w + 1) * z := by
  let a : Polynomial R := X ^ n * C ⟨c, hc⟩
  have ha : (a.map R.subtype).eval (U ^ b) = U ^ (b * n) * c := by
    simp only [a, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      eval_mul, eval_pow, eval_X, eval_C, pow_mul]
    rfl
  let v := s * (U ^ (b * n - 1) * c) * (U ^ (b * n) * c)
  have hv : v ∈ S := S.mul_mem
    (S.mul_mem (hrs hs) (S.mul_mem (S.pow_mem huS _) (hrs hc)))
    (S.mul_mem (S.pow_mem huS _) (hrs hc))
  have hfactor : s * (U ^ (b * n) * c) ^ 2 = U * v := by
    have hpow : U ^ (b * n - 1) * U = U ^ (b * n) := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.mul_pos hb hn)]
    unfold v
    rw [show U * (s * (U ^ (b * n - 1) * c) * (U ^ (b * n) * c)) =
      s * ((U ^ (b * n - 1) * U) * c) * (U ^ (b * n) * c) by ring, hpow]
    ring
  have aux (k : ℕ) : ∃ f : Polynomial R, ∃ z ∈ S,
      T - (f.map R.subtype).eval (U ^ b) = U ^ k * z := by
    induction k with
    | zero =>
      exact ⟨0, T, hT, by simp⟩
    | succ k ih =>
      obtain ⟨f, z, hz, he⟩ := ih
      refine ⟨a + C (⟨s, hs⟩ : R) * a ^ 2 * f, v * z, S.mul_mem hv hz, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, map_C,
        Polynomial.map_pow, eval_add, eval_mul, eval_C, eval_pow, ha]
      change T - (U ^ (b * n) * c + s * (U ^ (b * n) * c) ^ 2 *
        (f.map R.subtype).eval (U ^ b)) = _
      conv_lhs => lhs; rw [eq]
      rw [add_sub_add_left_eq_sub, ← mul_sub, he, hfactor, pow_succ]
      ring
  obtain ⟨f, z, hz, h⟩ := aux (w + 1)
  refine ⟨f.map R.subtype, ?_, z, hz, h⟩
  intro i
  rw [coeff_map]
  exact (f.coeff i).property

end Kepler.Moving

end ArchivoV2Trunc

-- V2/Offsets.lean
section ArchivoV2Offsets

/-! # Desfases sublineales en ventanas de longitud fija -/


open Filter Topology Kepler.Fib
namespace Kepler.Moving

/-- Un número fijo de pasos multiplica los cocientes límite. -/
theorem ratio_steps {u : ℕ → ℕ} (hpos : ∀ k, 0 < u k) {r : ℝ}
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 r)) (j : ℕ) :
    Tendsto (fun k => (u (k + j) : ℝ) / u k) atTop (𝓝 (r ^ j)) := by
  induction j with
  | zero =>
    have hn (k : ℕ) : (u k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos k).ne'
    simp only [Nat.add_zero, div_self (hn _), pow_zero]
    exact tendsto_const_nhds
  | succ j ih =>
    rw [pow_succ']
    refine ((hlim.comp (tendsto_add_atTop_nat j)).mul ih).congr' (Eventually.of_forall fun k => ?_)
    have hn : (u (k + j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos _).ne'
    simp only [Function.comp_apply, ← Nat.add_assoc, div_mul_div_cancel₀ hn]

theorem quotient_ratio {u : ℕ → ℕ} (hu : StrictMono u) (hpos : ∀ i, 0 < u i)
    {d : ℕ} (hd : 0 < d) :
    Tendsto (fun k => ((u k / d : ℕ) : ℝ) / u k) atTop (𝓝 (1 / (d : ℝ))) := by
  have ht : Tendsto (fun k => (u k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop
  have hmod : Tendsto (fun k => ((u k % d : ℕ) : ℝ) / u k) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x := (d : ℝ))).div_atTop ht)
      (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun k => div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt _ hd).le)
        (Nat.cast_nonneg _))
  have h := (hmod.const_sub 1).div_const (d : ℝ)
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun k => ?_)
  have hm : ((u k % d : ℕ) : ℝ) + d * ((u k / d : ℕ) : ℝ) = u k := by
    exact_mod_cast Nat.mod_add_div (u k) d
  have hn : (u k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos _).ne'
  dsimp only
  rw [div_eq_iff (Nat.cast_ne_zero.mpr hd.ne'), sub_eq_iff_eq_add', div_mul_eq_mul_div,
    mul_comm _ (d : ℝ), ← add_div, hm, div_self hn]

/-- La diferencia entre el exponente verdadero y el exponente modelado,
dividida por el índice de referencia, tiende a cero. -/
theorem offset_limit {u : ℕ → ℕ} (hu : StrictMono u) (hpos : ∀ i, 0 < u i)
    {a b : ℕ} (hb : 2 ≤ b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)))
    {L j : ℕ} (hj : j ≤ L + 1) :
    Tendsto (fun k => ((u (k + j) : ℝ) -
      ((a ^ j * b ^ (L + 1 - j) * (u k / b ^ (L + 1)) : ℕ) : ℝ)) / u k) atTop (𝓝 0) := by
  have hb' : 0 < b := by omega
  have hpow : (b : ℝ) ^ (L + 1) = (b : ℝ) ^ j * (b : ℝ) ^ (L + 1 - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  have hw : ((a ^ j * b ^ (L + 1 - j) : ℕ) : ℝ) * (1 / ((b ^ (L + 1) : ℕ) : ℝ)) =
      ((a : ℝ) / b) ^ j := by
    rw [mul_one_div, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, hpow, div_pow,
      mul_div_mul_right _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hb'.ne'))]
  have hq := quotient_ratio hu hpos (pow_pos hb' (L + 1))
  have hf := (ratio_steps hpos hlim j).sub (hq.const_mul ((a ^ j * b ^ (L + 1 - j) : ℕ) : ℝ))
  rw [hw, sub_self] at hf
  simpa only [Nat.cast_mul, sub_div, mul_div_assoc] using hf

/-- Para cualquier base positiva, un desfase sublineal da una potencia
de crecimiento subexponencial. Se calcula el logaritmo del cociente
antes de estimarlo, conservando la cancelación entre los dos exponentes. -/
theorem slow_power_ratio {u p q : ℕ → ℕ} (hpos : ∀ i, 0 < u i)
    (hd : Tendsto (fun k => ((p k : ℝ) - q k) / u k) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) : Slow u (mk fun k => x ^ (p k) / x ^ (q k)) := by
  intro ε hε
  have h := hd.mul_const (Real.log x)
  rw [zero_mul] at h
  have hnn : 0 ≤ mk (fun k => x ^ (p k) / x ^ (q k)) :=
    Germ.coe_le.mpr (Eventually.of_forall fun _ => div_nonneg
      (pow_nonneg hx.le _) (pow_nonneg hx.le _))
  rw [abs_of_nonneg hnn]
  apply Germ.coe_le.mpr
  apply Eventually.filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [h.eventually (gt_mem_nhds hε)] with k hk
  change ((p k : ℝ) - q k) / u k * Real.log x < ε at hk
  rw [div_mul_eq_mul_div] at hk
  rw [← Real.log_le_iff_le_exp (div_pos (pow_pos hx _) (pow_pos hx _)),
    Real.log_div (pow_ne_zero _ hx.ne') (pow_ne_zero _ hx.ne'),
    Real.log_pow, Real.log_pow, ← sub_mul]
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr (hpos k))).mp hk).le

/-- El factor exacto de desfase es una potencia de una unidad algebraica.
Todos sus conjugados tienen crecimiento subexponencial en u. -/
theorem offset_factor {u : ℕ → ℕ} (hu : StrictMono u) (hpos : ∀ i, 0 < u i)
    {a b : ℕ} (hb : 2 ≤ b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)))
    {E : Subfield ℝ} [NumberField E] (htE : t ∈ E) {L j : ℕ} (hj : j ≤ L + 1) :
    ∃ c : H, c ∈ R u hu E ∧ c ≠ 0 ∧
      (mk fun k => t ^ (u (k + j))) =
        (mk fun k => t ^ (u k / b ^ (L + 1))) ^ (a ^ j * b ^ (L + 1 - j)) * c := by
  let d := b ^ (L + 1)
  let W := a ^ j * b ^ (L + 1 - j)
  let p (k : ℕ) := u (k + j)
  let q (k : ℕ) := W * (u k / d)
  let e : E := ⟨t, htE⟩
  have he : IsIntegral ℤ e := t_integral e rfl
  have he0 : e ≠ 0 := fun h => t_pos.ne' (congrArg (fun v : E => (v : ℝ)) h)
  have hei : IsIntegral ℤ e⁻¹ := by
    have h : e⁻¹ = 1 + e := by
      apply Subtype.ext
      change t⁻¹ = 1 + t
      rw [t, inv_inv, Real.inv_goldenRatio]
      linarith only [Real.goldenRatio_add_goldenConj]
    rw [h]
    exact (isIntegral_one (R := ℤ) (B := E)).add he
  let v (k : ℕ) := e ^ (p k) / e ^ (q k)
  let c := mk (fun k => t ^ (p k) / t ^ (q k))
  refine ⟨c, mem_R_iff.mpr ⟨v, ?_, ?_, ?_⟩, ?_, ?_⟩
  · apply congrArg mk
    funext k
    change _ = E.subtype (e ^ (p k) / e ^ (q k))
    rw [map_div₀, map_pow, map_pow]
    rfl
  · intro k
    unfold v
    rw [div_eq_mul_inv, ← inv_pow]
    exact (he.pow _).mul (hei.pow _)
  · intro σ
    have hσ : 0 < ‖σ e‖ := norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr he0)
    simp only [v, map_div₀, map_pow, norm_div, norm_pow]
    exact slow_power_ratio hpos (offset_limit hu hpos hb hlim hj) hσ
  · have hc : 0 < c := Germ.coe_pos.mpr (Eventually.of_forall fun _ =>
      div_pos (pow_pos t_pos _) (pow_pos t_pos _))
    exact hc.ne'
  · unfold c
    rw [← map_pow, ← map_mul]
    apply congrArg mk
    funext k
    change t ^ (p k) = (t ^ (u k / d)) ^ W * (t ^ (p k) / t ^ (q k))
    rw [← pow_mul, Nat.mul_comm _ W, mul_div_cancel₀ _ (pow_ne_zero _ t_pos.ne')]

end Kepler.Moving

end ArchivoV2Offsets

-- V2/Block.lean
section ArchivoV2Block

/-! # Truncación de un bloque de longitud fija en la ventana móvil -/


open Filter Topology Kepler.Fib Polynomial
namespace Kepler.Moving

/-- El signo alternante tiene cuadrado uno y por ello pertenece a
cualquier subanillo del cuerpo de gérmenes. -/
theorem sign_mem (A : Subring H) (v : ℕ → ℕ) :
    mk (fun k => (-1 : ℝ) ^ v k) ∈ A := by
  have sq : (mk (fun k => (-1 : ℝ) ^ v k)) ^ 2 = 1 := by
    rw [← map_pow, ← map_one mk]
    apply congrArg mk
    funext k
    change ((-1 : ℝ) ^ v k) ^ 2 = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]
  rcases sq_eq_one_iff.mp sq with h | h
  · rw [h]
    exact A.one_mem
  · rw [h]
    exact A.neg_mem A.one_mem

theorem row_eq (u : ℕ → ℕ) (hp : ∀ i, 0 < u i) (j : ℕ) :
    mk (fun k => term u (k + j)) =
      (mk fun k => t ^ u (k + j)) +
        (mk fun k => (-1 : ℝ) ^ u (k + j)) * (mk fun k => t ^ u (k + j)) ^ 2 *
          mk (fun k => term u (k + j)) := by
  rw [← map_pow, ← map_mul, ← map_mul, ← map_add]
  apply congrArg mk
  funext k
  let n := u (k + j)
  change term u (k + j) = t ^ n + (-1 : ℝ) ^ n * (t ^ n) ^ 2 * term u (k + j)
  have hden := lt_of_lt_of_le (sub_pos.mpr t_lt_one) (denom_ge n (hp _))
  have he : term u (k + j) * (1 - (-1 : ℝ) ^ n * t ^ (2 * n)) = t ^ n :=
    (eq_div_iff hden.ne').mp (binet_recip n (hp _))
  rw [mul_comm, sub_mul, one_mul] at he
  rw [← pow_mul, Nat.mul_comm n 2]
  exact sub_eq_iff_eq_add.mp he

/-- Hasta el último índice incluido, todos los exponentes principales
son múltiplos positivos de b. El resto total tiene orden mayor que el
exponente principal del primer término omitido. -/
theorem block {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    {a b : ℕ} (hab : b < a) (hb : 2 ≤ b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)))
    {E : Subfield ℝ} [NumberField E] (htE : t ∈ E) (L : ℕ)
    (hU : (mk fun k => t ^ (u k / b ^ (L + 1))) ∈ S u hu) :
    let U := mk fun k => t ^ (u k / b ^ (L + 1))
    let w := a ^ (L + 1)
    ∃ f : Polynomial H, (∀ i, f.coeff i ∈ R u hu E) ∧
      ∃ z ∈ S u hu, (mk fun k => ∑ j ∈ Finset.range (L + 1), term u (k + j)) -
        f.eval (U ^ b) = U ^ (w + 1) * z := by
  intro U w
  have hb0 : 0 < b := lt_of_lt_of_le (by decide : 0 < 2) hb
  have ha0 := hb0.trans hab
  have hrs := R_le_S u hu E
  have one (j : ℕ) (hj : j ≤ L) :
      ∃ f : Polynomial H, (∀ i, f.coeff i ∈ R u hu E) ∧
        ∃ z ∈ S u hu, (mk fun k => term u (k + j)) - f.eval (U ^ b) = U ^ (w + 1) * z := by
    obtain ⟨c, hc, _, hc'⟩ := offset_factor hu hp hb hlim htE (Nat.le_succ_of_le hj)
    let n := a ^ j * b ^ (L - j)
    have hn : 0 < n := Nat.mul_pos (pow_pos ha0 _) (pow_pos hb0 _)
    have hd : a ^ j * b ^ (L + 1 - j) = b * n := by
      rw [Nat.succ_sub hj, pow_succ', mul_left_comm]
    rw [hd] at hc'
    have hT : (mk fun k => term u (k + j)) ∈ S u hu := by
      obtain ⟨h, hh, he⟩ := term_scaled u hu hp j
      rw [he, hc']
      exact (S u hu).mul_mem ((S u hu).mul_mem ((S u hu).pow_mem hU _) (hrs hc)) hh
    have he := row_eq u hp j
    rw [hc'] at he
    exact one_trunc _ _ hrs hU hc (sign_mem _ (fun k => u (k + j))) hT hb0 hn he w
  have partial_sum (m : ℕ) (hm : m ≤ L + 1) :
      ∃ f : Polynomial H, (∀ i, f.coeff i ∈ R u hu E) ∧
        ∃ z ∈ S u hu, (mk fun k => ∑ j ∈ Finset.range m, term u (k + j)) -
          f.eval (U ^ b) = U ^ (w + 1) * z := by
    induction m with
    | zero =>
      refine ⟨0, fun i => ?_, 0, (S u hu).zero_mem, ?_⟩
      · rw [coeff_zero]
        exact (R u hu E).zero_mem
      · simp
        rfl
    | succ m ih =>
      obtain ⟨f, hf, z, hz, hfz⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨g, hg, y, hy, hgy⟩ := one m (Nat.le_of_succ_le_succ hm)
      refine ⟨f + g, fun i => ?_, z + y, (S u hu).add_mem hz hy, ?_⟩
      · rw [coeff_add]
        exact (R u hu E).add_mem (hf i) (hg i)
      · have hsum : (mk fun k => ∑ j ∈ Finset.range (m + 1), term u (k + j)) =
            (mk fun k => ∑ j ∈ Finset.range m, term u (k + j)) + (mk fun k => term u (k + m)) := by
          rw [← map_add]
          apply congrArg mk
          funext k
          exact Finset.sum_range_succ _ _
        rw [hsum, eval_add, add_sub_add_comm, hfz, hgy, mul_add]
  exact partial_sum (L + 1) le_rfl

end Kepler.Moving

end ArchivoV2Block

-- V2/Unit.lean
section ArchivoV2Unit

/-! A perturbation by the small parameter preserves units of the slow subring. -/


namespace Kepler.Moving

theorem perturb_unit {u : ℕ → ℕ} (hu : StrictMono u) {U x z : H}
    (htiny : ∀ y : H, y ∈ S u hu → |U * y| < 1)
    (hU : U ∈ S u hu) (hx : x ∈ S u hu) (hi : x⁻¹ ∈ S u hu) (hne : x ≠ 0)
    (hz : z ∈ S u hu) :
    x + U * z ∈ S u hu ∧ (x + U * z)⁻¹ ∈ S u hu ∧ x + U * z ≠ 0 := by
  have hm := (S u hu).mul_mem hz hi
  have ht := htiny _ ((S u hu).add_mem hm hm)
  rw [mul_add, ← mul_assoc] at ht
  have hl := (abs_lt.mp ht).1
  have hp : 0 < 1 + U * z * x⁻¹ := by linarith only [hl]
  have hbound : |(1 + U * z * x⁻¹)⁻¹| ≤ mk (fun _ => (1 : ℝ) + 1) := by
    rw [abs_of_pos (inv_pos.mpr hp), inv_eq_one_div]
    change (1 : H) / (1 + U * z * x⁻¹) ≤ (1 : H) + 1
    exact (div_le_iff₀ hp).mpr (by linarith only [hl])
  have hs : (1 + U * z * x⁻¹)⁻¹ ∈ S u hu :=
    mem_iff.mpr (slow_of_abs_le_const u hu hbound)
  have heq : x + U * z = (1 + U * z * x⁻¹) * x := by
    rw [add_mul, one_mul, mul_assoc (U * z), inv_mul_cancel₀ hne, mul_one]
  refine ⟨(S u hu).add_mem hx ((S u hu).mul_mem hU hz), ?_, ?_⟩
  · rw [heq, mul_inv_rev]
    exact (S u hu).mul_mem hi hs
  · rw [heq]
    exact mul_ne_zero hp.ne' hne

end Kepler.Moving

end ArchivoV2Unit

-- V2/Auxiliary.lean
section ArchivoV2Auxiliary

/-! The exponent of the first omitted term does not belong to the block lattice. -/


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

end ArchivoV2Auxiliary

-- V2/Mass.lean
section ArchivoV2Mass

/-! The cost of specializing the first variable, uniformly over all conjugates. -/


open Filter
namespace Kepler.Moving

theorem exp_nat_le_pow {C : ℝ} (hC : Real.exp 1 ≤ C) (n : ℕ) :
    Real.exp (n : ℝ) ≤ C ^ n := by
  simpa only [← Real.exp_natCast_mul, mul_one] using
    (pow_le_pow_left₀ (Real.exp_pos _).le hC n)

/-- The number of terms and the subexponential coefficients together cost at most
two copies of D u(k). The powers of the specialization cost at most four more. -/
theorem mass_eval {u : ℕ → ℕ} (hu : StrictMono u) {b D L : ℕ} (hD : 0 < D)
    {E : Subfield ℝ} [NumberField E] (a : E) {C : ℝ} (hC : Real.exp 1 ≤ C)
    (ha : ∀ σ : E →ₐ[ℚ] ℂ, ‖σ a‖ ≤ C)
    (v : Fin (D * (4 * b ^ L)) → Fin (D + 1) → ℕ → E)
    (hv : ∀ i j (σ : E →ₐ[ℚ] ℂ), Slow u (mk fun k => ‖σ (v i j k)‖)) :
    ∀ᶠ k in F, ∀ σ : E →ₐ[ℚ] ℂ,
      ∑ j, ‖σ (∑ i, v i j k * ((a ^ (u k / b ^ (L + 1))) ^ b) ^ i.val)‖ ≤
        (C ^ 6) ^ (D * u k) := by
  have hC1 : 1 ≤ C := (Real.one_le_exp zero_le_one).trans hC
  have hC0 := zero_le_one.trans hC1
  let A := D * (4 * b ^ L)
  have hev : ∀ᶠ k in F, ∀ (i : Fin A) (j : Fin (D + 1)) (σ : E →ₐ[ℚ] ℂ),
      ‖σ (v i j k)‖ ≤ Real.exp (u k : ℝ) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun σ => ?_
    have h := (le_abs_self _).trans (hv i j σ 1 zero_lt_one)
    simpa only [eg, mk_le_iff, one_mul] using h
  have hcount : ∀ᶠ k in F, (D + 1) * A ≤ u k :=
    (hu.tendsto_atTop.eventually (eventually_ge_atTop _)).filter_mono Nat.hyperfilter_le_atTop
  filter_upwards [hev, hcount] with k hk hcard
  intro σ
  let N := D * u k
  have hexp : Real.exp (u k : ℝ) ≤ C ^ N :=
    (exp_nat_le_pow hC _).trans (pow_le_pow_right₀ hC1 (Nat.le_mul_of_pos_left _ hD))
  have hcard' : (((D + 1) * A : ℕ) : ℝ) ≤ C ^ N := by
    refine (Nat.cast_le.mpr hcard).trans ?_
    exact (le_add_of_nonneg_right zero_le_one).trans ((Real.add_one_le_exp _).trans hexp)
  calc
    _ ≤ ∑ _j : Fin (D + 1), ∑ _i : Fin A, C ^ N * C ^ (4 * N) := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_sum]
      apply norm_sum_le_of_le
      intro i _
      rw [map_mul, norm_mul, ← pow_mul, ← pow_mul, map_pow, norm_pow]
      have hwidth := width_le (n := u k) i
      exact mul_le_mul ((hk i j σ).trans hexp)
        ((pow_le_pow_left₀ (norm_nonneg _) (ha σ) _).trans
          (pow_le_pow_right₀ hC1 (by simpa only [N, Nat.mul_assoc] using hwidth)))
        (by positivity) (pow_nonneg hC0 _)
    _ = (((D + 1) * A : ℕ) : ℝ) * (C ^ N * C ^ (4 * N)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, mul_assoc]
    _ ≤ C ^ N * (C ^ N * C ^ (4 * N)) :=
      mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ = (C ^ 6) ^ (D * u k) := by
      rw [← pow_add, ← pow_add, ← pow_mul]
      change C ^ (N + (N + 4 * N)) = C ^ (6 * N)
      congr 1
      omega

end Kepler.Moving

end ArchivoV2Mass

-- V2/Main.lean
section ArchivoV2Main

/-! Simultaneous specialization of all the estimates and the unconditional theorem. -/


open Filter Topology Kepler.Fib Kepler.Plan
namespace Kepler.Moving

/-- All moving polynomials are specialized at a single genuine natural index
for each degree. The exponential base is chosen before that degree. -/
theorem ventanas_moviles : VentanasMoviles := by
  intro u hu hp a b hab hb hcop hlim E hE htE
  let α : E := ⟨t, htE⟩
  obtain ⟨c,hc⟩ := Finite.bddAbove_range (fun σ : E →ₐ[ℚ] ℂ => ‖σ α‖)
  let C := max (Real.exp 1) c
  have hC : Real.exp 1 ≤ C := le_max_left _ _
  have hC2 : 2 ≤ C := by
    have h := Real.add_one_le_exp 1
    exact (show (2:ℝ) ≤ Real.exp 1 by linarith).trans hC
  have hα (σ : E →ₐ[ℚ] ℂ) : ‖σ α‖ ≤ C :=
    (hc (Set.mem_range_self σ)).trans (le_max_right _ _)
  refine ⟨C ^ 6,hC2.trans (le_self_pow₀ (one_le_two.trans hC2) (by decide)),?_⟩
  intro D hD
  obtain ⟨L,hgap⟩ := choose_length hab hb D
  obtain ⟨P,hP,hne,z,hz,he⟩ := auxiliary hu hp hab hb hcop hlim htE hD hgap
  have reps := fun i j => mem_R_iff.mp (hP i j)
  choose v hv hi hslow using reps
  have hmass := mass_eval (b := b) (L := L) hu hD α hC hα v hslow
  let Z (k : ℕ) := ∑ j, (spec v α u b L k j : ℝ) * tail u k ^ j.val
  have hZ : mk Z = evalAux P ((mk fun k => t ^ (u k / b ^ (L + 1))) ^ b) (mk (tail u)) :=
    spec_eval v α u b L rfl P hv
  have hb' : 0 < b := by omega
  have hs := small_real (z := Z) (L := L) hb' hD
    (tiny u hu _ (pow_pos hb' _) z hz) (hZ ▸ hne) (hZ.trans he) (hu := hu)
  obtain ⟨k,h1,h2⟩ := (hmass.and hs).exists
  exact ⟨k,spec v α u b L k,spec_integral v α u b L rfl hi k,h1,h2⟩

/-- The real series is convergent on every strictly increasing sequence. -/
theorem summable_reciprocal_fibonacci (u : ℕ → ℕ) (hmono : StrictMono u) :
    Summable (fun k => 1 / (Nat.fib (u k) : ℝ)) :=
  series_summable hmono

/-- A nonintegral rational limiting ratio above one forces transcendence. -/
theorem fibonacci_rational_limit (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (a b : ℕ) (hab : b < a) (hb : 2 ≤ b) (hcop : a.Coprime b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b))) :
    Transcendental ℚ (∑' k, 1 / (Nat.fib (u k) : ℝ)) :=
  trascendencia_condicional ventanas_moviles u hmono hu a b hab hb hcop hlim

end Kepler.Moving

end ArchivoV2Main

-- Lambert/Basic.lean
section ArchivoLambertBasic

/-! Base, término y cola de Lambert. -/


open Filter Topology Kepler.Moving
namespace Kepler.Lambert
noncomputable section

def t (B : ℕ) : ℝ := (B : ℝ)⁻¹

theorem t_pos {B : ℕ} (hB : 2 ≤ B) : 0 < t B :=
  inv_pos.mpr (Nat.cast_pos.mpr (by omega))

theorem t_lt_one {B : ℕ} (hB : 2 ≤ B) : t B < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < B by omega))

def term (B : ℕ) (u : ℕ → ℕ) (k : ℕ) : ℝ := 1 / ((B : ℝ) ^ u k - 1)

def cola {E : Type} [Field E] (B : ℕ) (u : ℕ → ℕ) (s : E) (k : ℕ) : E :=
  s - ∑ i ∈ Finset.range k, 1 / ((B : E) ^ u i - 1)

def tail (B : ℕ) (u : ℕ → ℕ) (k : ℕ) : ℝ :=
  cola B u (∑' i, 1 / ((B : ℝ) ^ u i - 1)) k

end
end Kepler.Lambert

end ArchivoLambertBasic

-- Lambert/Fractions.lean
section ArchivoLambertFractions

/-!
# Fracciones de crecimiento subexponencial

Los desfases en base entera introducen denominadores. Aquí los controlamos
en el anillo de fracciones de los gérmenes enteros lentos y limpiamos de
una vez los denominadores de una familia finita de coeficientes.
-/


open Filter Topology Kepler.Moving
namespace Kepler.Lambert
noncomputable section

/-- Fracciones de gérmenes enteros cuyo crecimiento es lento en toda inmersión. -/
def Fr (u : ℕ → ℕ) (hu : StrictMono u) (E : Subfield ℝ) [NumberField E] : Subring H where
  carrier := {x | ∃ d ∈ R u hu E, d ≠ 0 ∧ d * x ∈ R u hu E}
  zero_mem' := ⟨1, one_mem _, one_ne_zero, by rw [one_mul]; exact zero_mem _⟩
  one_mem' := ⟨1, one_mem _, one_ne_zero, by rw [one_mul]; exact one_mem _⟩
  neg_mem' := by
    rintro x ⟨d, hd, hd0, hdx⟩
    exact ⟨d, hd, hd0, by rw [mul_neg]; exact neg_mem hdx⟩
  mul_mem' := by
    rintro x y ⟨d, hd, hd0, hdx⟩ ⟨e, he, he0, hey⟩
    refine ⟨d * e, mul_mem hd he, mul_ne_zero hd0 he0, ?_⟩
    rw [mul_mul_mul_comm]
    exact mul_mem hdx hey
  add_mem' := by
    rintro x y ⟨d, hd, hd0, hdx⟩ ⟨e, he, he0, hey⟩
    refine ⟨d * e, mul_mem hd he, mul_ne_zero hd0 he0, ?_⟩
    rw [mul_add, mul_assoc, mul_assoc, mul_left_comm d e x]
    exact add_mem (mul_mem he hdx) (mul_mem hd hey)

theorem mem_Fr_iff {u : ℕ → ℕ} {hu : StrictMono u} {E : Subfield ℝ} [NumberField E]
    {x : H} : x ∈ Fr u hu E ↔ ∃ d ∈ R u hu E, d ≠ 0 ∧ d * x ∈ R u hu E :=
  Iff.rfl

theorem Fr_le_S (u : ℕ → ℕ) (hu : StrictMono u) (E : Subfield ℝ) [NumberField E] :
    Fr u hu E ≤ S u hu := by
  intro x hx
  obtain ⟨d, hd, hd0, hdx⟩ := mem_Fr_iff.mp hx
  have h := mul_mem (inv_mem_S hd hd0) (R_le_S u hu E hdx)
  rwa [inv_mul_cancel_left₀ hd0] at h

theorem inv_Fr_mem_S {u : ℕ → ℕ} {hu : StrictMono u} {E : Subfield ℝ} [NumberField E]
    {x : H} (hx : x ∈ Fr u hu E) (hne : x ≠ 0) : x⁻¹ ∈ S u hu := by
  obtain ⟨d, hd, hd0, hdx⟩ := mem_Fr_iff.mp hx
  apply Fr_le_S u hu E
  refine mem_Fr_iff.mpr ⟨d * x, hdx, mul_ne_zero hd0 hne, ?_⟩
  rwa [mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- Un solo denominador para todos los coeficientes de la matriz auxiliar. -/
theorem clear_aux {u : ℕ → ℕ} {hu : StrictMono u} {E : Subfield ℝ} [NumberField E]
    {m n : ℕ} {P : Fin m → Fin n → H} (hP : ∀ i j, P i j ∈ Fr u hu E) :
    ∃ d ∈ R u hu E, d ≠ 0 ∧ ∀ i j, d * P i j ∈ R u hu E := by
  have h (s : Finset (Fin m × Fin n)) :
      ∃ d ∈ R u hu E, d ≠ 0 ∧ ∀ a ∈ s, d * P a.1 a.2 ∈ R u hu E := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨d, hd, hd0, hdP⟩ := ih
      obtain ⟨e, he, he0, heP⟩ := mem_Fr_iff.mp (hP a.1 a.2)
      refine ⟨d * e, mul_mem hd he, mul_ne_zero hd0 he0, ?_⟩
      intro b hb
      rw [mul_assoc]
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact mul_mem hd heP
      · rw [mul_left_comm]
        exact mul_mem he (hdP b hb)
  obtain ⟨d, hd, hd0, hdP⟩ := h Finset.univ
  exact ⟨d, hd, hd0, fun i j => hdP (i,j) (Finset.mem_univ _)⟩

end
end Kepler.Lambert

end ArchivoLambertFractions

-- Lambert/Offsets.lean
section ArchivoLambertOffsets

/-! El coste conjunto de los dos signos del desfase se controla en Fr. -/


open Filter Topology Kepler.Moving
namespace Kepler.Lambert

/-- La parte positiva de un desfase sublineal también es sublineal. -/
theorem offset_nat {u p q : ℕ → ℕ}
    (hd : Tendsto (fun k => ((p k : ℝ) - q k) / u k) atTop (𝓝 0)) :
    Tendsto (fun k => (((p k - q k : ℕ) : ℝ) - (0 : ℕ)) / u k) atTop (𝓝 0) := by
  have ht := hd.abs
  rw [abs_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro k
    simp only [Nat.cast_zero, sub_zero]
    positivity
  · intro k
    simp only [Nat.cast_zero, sub_zero]
    by_cases h : q k ≤ p k
    · rw [Nat.cast_sub h]
      exact le_abs_self _
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero, zero_div]
      exact abs_nonneg _

theorem diff_mem {B : ℕ} (hB : 2 ≤ B) {u p q : ℕ → ℕ}
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (hd : Tendsto (fun k => ((p k : ℝ) - q k) / u k) atTop (𝓝 0))
    (E : Subfield ℝ) [NumberField E] :
    (mk fun k => (B : ℝ) ^ (p k - q k)) ∈ R u hu E := by
  refine mem_R_iff.mpr ⟨fun k => (B : E) ^ (p k - q k), ?_,
    fun k => (isIntegral_natCast B).pow _, fun σ => ?_⟩
  · simp
  · simp only [map_pow, map_natCast, norm_pow, Complex.norm_natCast]
    have hx : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
    simpa only [pow_zero, div_one] using
      (slow_power_ratio (p := fun k => p k - q k) (q := fun _ => 0) hp (offset_nat hd) hx)

theorem factor_mem {B : ℕ} (hB : 2 ≤ B) {u p q : ℕ → ℕ}
    (hu : StrictMono u) (hp : ∀ k, 0 < u k)
    (hd : Tendsto (fun k => ((p k : ℝ) - q k) / u k) atTop (𝓝 0))
    (E : Subfield ℝ) [NumberField E] :
    (mk fun k => t B ^ p k / t B ^ q k) ∈ Fr u hu E := by
  have hd' : Tendsto (fun k => ((q k : ℝ) - p k) / u k) atTop (𝓝 0) := by
    simpa only [← neg_div, neg_sub, neg_zero] using hd.neg
  have hx : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < mk (fun k => (B : ℝ) ^ (p k - q k)) :=
    Germ.coe_pos.mpr (Eventually.of_forall fun _ => pow_pos hx _)
  refine mem_Fr_iff.mpr ⟨_, diff_mem hB hu hp hd E, hpos.ne', ?_⟩
  suffices (mk fun k => (B : ℝ) ^ (p k - q k)) *
      (mk fun k => t B ^ p k / t B ^ q k) = mk (fun k => (B : ℝ) ^ (q k - p k)) by
    rw [this]
    exact diff_mem hB hu hp hd' E
  rw [← map_mul]
  apply congrArg mk
  funext k
  simp only [Pi.mul_apply, t, inv_pow, inv_div_inv, ← mul_div_assoc]
  rw [div_eq_iff (pow_ne_zero _ hx.ne'), ← pow_add, ← pow_add,
    show p k - q k + q k = q k - p k + p k by omega]

/-- Exactitud del desfase incluso cuando cambia de signo infinitas veces. -/
theorem offset_factor {B : ℕ} (hB : 2 ≤ B)
    {u : ℕ → ℕ} (hu : StrictMono u) (hpos : ∀ i, 0 < u i)
    {a b : ℕ} (hb : 2 ≤ b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)))
    (E : Subfield ℝ) [NumberField E] {L j : ℕ} (hj : j ≤ L + 1) :
    ∃ c : H, c ∈ Fr u hu E ∧ c ≠ 0 ∧
      (mk fun k => t B ^ (u (k + j))) =
        (mk fun k => t B ^ (u k / b ^ (L + 1))) ^ (a ^ j * b ^ (L + 1 - j)) * c := by
  let d := b ^ (L + 1)
  let W := a ^ j * b ^ (L + 1 - j)
  let p (k : ℕ) := u (k + j)
  let q (k : ℕ) := W * (u k / d)
  let c := mk (fun k => t B ^ (p k) / t B ^ (q k))
  have hc : 0 < c := Germ.coe_pos.mpr (Eventually.of_forall fun _ =>
    div_pos (pow_pos (t_pos hB) _) (pow_pos (t_pos hB) _))
  refine ⟨c, factor_mem hB hu hpos (offset_limit hu hpos hb hlim hj) E, hc.ne', ?_⟩
  unfold c
  rw [← map_pow, ← map_mul]
  apply congrArg mk
  funext k
  change t B ^ (p k) = (t B ^ (u k / d)) ^ W * (t B ^ (p k) / t B ^ (q k))
  rw [← pow_mul, Nat.mul_comm _ W, mul_div_cancel₀ _ (pow_ne_zero _ (t_pos hB).ne')]

end Kepler.Lambert

end ArchivoLambertOffsets

-- Lambert/Tails.lean
section ArchivoLambertTails

/-! Términos y colas de la serie de Lambert en la escala geométrica B⁻ⁿ. -/


open Filter Topology Kepler.Moving
namespace Kepler.Lambert
noncomputable section

/-- El denominador de la serie geométrica permanece separado de cero. -/
theorem denom_ge {B : ℕ} (hB : 2 ≤ B) {n : ℕ} (hn : 0 < n) :
    1 - t B ≤ 1 - t B ^ n :=
  sub_le_sub_left (pow_le_of_le_one (t_pos hB).le (t_lt_one hB).le hn.ne') _

theorem term_eq {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hp : ∀ i, 0 < u i) (k : ℕ) :
    term B u k = t B ^ u k / (1 - t B ^ u k) := by
  have hb : (1 : ℝ) < B := by exact_mod_cast (show 1 < B by omega)
  have h₁ := sub_pos.mpr (one_lt_pow₀ hb (hp k).ne')
  have h₂ := (sub_pos.mpr (t_lt_one hB)).trans_le (denom_ge hB (hp k))
  have hinv : t B ^ u k * (B : ℝ) ^ u k = 1 := by
    rw [← mul_pow, t, inv_mul_cancel₀ (zero_lt_one.trans hb).ne', one_pow]
  rw [term, div_eq_div_iff h₁.ne' h₂.ne', one_mul, mul_sub, hinv, mul_one]

theorem term_bounds {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hp : ∀ i, 0 < u i) (k : ℕ) :
    t B ^ u k / 2 ≤ term B u k ∧ term B u k ≤ t B ^ u k / (1 - t B) := by
  have hd := denom_ge hB (hp k)
  have h₀ := sub_pos.mpr (t_lt_one hB)
  have ht := pow_nonneg (t_pos hB).le (u k)
  rw [term_eq hB u hp k]
  exact ⟨div_le_div_of_nonneg_left ht (h₀.trans_le hd)
      ((sub_le_self _ ht).trans one_le_two),
    div_le_div_of_nonneg_left ht h₀ hd⟩

theorem term_nonneg {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hp : ∀ i, 0 < u i) (k : ℕ) :
    0 ≤ term B u k :=
  (div_nonneg (pow_nonneg (t_pos hB).le _) (by norm_num : (0 : ℝ) ≤ 2)).trans
    (term_bounds hB u hp k).1

theorem series_summable {B : ℕ} (hB : 2 ≤ B) {u : ℕ → ℕ} (hu : StrictMono u)
    (hp : ∀ i, 0 < u i) : Summable (fun k => 1 / ((B : ℝ) ^ u k - 1)) := by
  have ht := summable_geometric_of_lt_one (t_pos hB).le (t_lt_one hB)
  exact Summable.of_nonneg_of_le (term_nonneg hB u hp) (fun k => (term_bounds hB u hp k).2)
    ((ht.comp_injective hu.injective).div_const (1 - t B))

theorem tail_eq_tsum {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hu : StrictMono u)
    (hp : ∀ i, 0 < u i) (k : ℕ) :
    tail B u k = ∑' i, term B u (i + k) := by
  unfold tail cola term
  rw [← (series_summable hB hu hp).sum_add_tsum_nat_add k, add_sub_cancel_left]

theorem tail_window {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hu : StrictMono u)
    (hp : ∀ i, 0 < u i) (k m : ℕ) :
    tail B u k - ∑ j ∈ Finset.range m, term B u (k + j) = tail B u (k + m) := by
  have hs : Summable (fun i => term B u (i + k)) :=
    (summable_nat_add_iff k).mpr (series_summable hB hu hp)
  rw [tail_eq_tsum hB u hu hp k, tail_eq_tsum hB u hu hp (k + m), ← hs.sum_add_tsum_nat_add m]
  have hs' : (∑ j ∈ Finset.range m, term B u (k + j)) =
      ∑ j ∈ Finset.range m, term B u (j + k) :=
    Finset.sum_congr rfl (fun j _ => by rw [Nat.add_comm k j])
  rw [hs', add_sub_cancel_left]
  simp only [Nat.add_assoc, Nat.add_comm m k]

theorem tail_nonneg {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hu : StrictMono u)
    (hp : ∀ i, 0 < u i) (k : ℕ) : 0 ≤ tail B u k := by
  rw [tail_eq_tsum hB u hu hp k]
  exact tsum_nonneg (fun i => term_nonneg hB u hp (i + k))

/-- El primer término da la cota inferior. La monotonía estricta basta para
mayorar toda la cola por una progresión geométrica. -/
theorem tail_bounds {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hu : StrictMono u)
    (hp : ∀ i, 0 < u i) (k : ℕ) :
    t B ^ u k / 2 ≤ tail B u k ∧ tail B u k ≤ t B ^ u k * ((1 - t B)⁻¹ / (1 - t B)) := by
  constructor
  · have hw := tail_window hB u hu hp k 1
    simp at hw
    exact (term_bounds hB u hp k).1.trans
      (sub_nonneg.mp (hw.symm ▸ tail_nonneg hB u hu hp (k + 1)))
  · have shift (i : ℕ) : u k + i ≤ u (i + k) := by
      induction i with
      | zero => simp
      | succ i ih => exact lt_of_le_of_lt ih (hu (show i + k < i.succ + k by omega))
    have hs : Summable (fun i => term B u (i + k)) :=
      (summable_nat_add_iff k).mpr (series_summable hB hu hp)
    have hg := ((summable_geometric_of_lt_one (t_pos hB).le (t_lt_one hB)).mul_left
      (t B ^ u k)).div_const (1 - t B)
    rw [tail_eq_tsum hB u hu hp k, ← mul_div_assoc,
      ← tsum_geometric_of_lt_one (t_pos hB).le (t_lt_one hB), ← tsum_mul_left, ← tsum_div_const]
    refine hs.tsum_le_tsum (fun i => ?_) hg
    rw [← pow_add]
    exact (term_bounds hB u hp (i + k)).2.trans (div_le_div_of_nonneg_right
      (pow_le_pow_of_le_one (t_pos hB).le (t_lt_one hB).le (shift i))
      (sub_pos.mpr (t_lt_one hB)).le)

theorem tail_scaled {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hu : StrictMono u)
    (hp : ∀ i, 0 < u i) (j : ℕ) :
    ∃ h : H, h ∈ S u hu ∧ h⁻¹ ∈ S u hu ∧ h ≠ 0 ∧
      mk (fun k => tail B u (k + j)) = (mk fun k => t B ^ u (k + j)) * h :=
  scale_bounded u hu _ _ ((1 - t B)⁻¹ / (1 - t B)) (fun _ => pow_pos (t_pos hB) _)
    (fun k => tail_bounds hB u hu hp (k + j))

theorem term_scaled {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hu : StrictMono u)
    (hp : ∀ i, 0 < u i) (j : ℕ) :
    ∃ h : H, h ∈ S u hu ∧
      mk (fun k => term B u (k + j)) = (mk fun k => t B ^ u (k + j)) * h := by
  obtain ⟨h, hh, _, _, he⟩ := scale_bounded u hu (fun k => term B u (k + j))
    (fun k => t B ^ u (k + j)) (1 - t B)⁻¹ (fun _ => pow_pos (t_pos hB) _)
    (fun k => by rw [← div_eq_mul_inv]; exact term_bounds hB u hp (k + j))
  exact ⟨h, hh, he⟩

/-- Identidad geométrica que permite truncar una fila en el anillo de gérmenes. -/
theorem row_eq {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hp : ∀ i, 0 < u i) (j : ℕ) :
    mk (fun k => term B u (k + j)) = (mk fun k => t B ^ u (k + j)) +
      (mk fun k => t B ^ u (k + j)) * mk (fun k => term B u (k + j)) := by
  rw [← map_mul, ← map_add]
  apply congrArg mk
  funext k
  change term B u (k + j) = t B ^ u (k + j) + t B ^ u (k + j) * term B u (k + j)
  have hd := (sub_pos.mpr (t_lt_one hB)).trans_le (denom_ge hB (hp (k + j)))
  have he := (eq_div_iff hd.ne').mp (term_eq hB u hp (k + j))
  rw [mul_comm, sub_mul, one_mul] at he
  exact sub_eq_iff_eq_add.mp he

end
end Kepler.Lambert

end ArchivoLambertTails

-- Lambert/Trunc.lean
section ArchivoLambertTrunc

/-! # Truncación de una fila geométrica

El argumento usa la ecuación funcional en un solo punto.
Cada iteración aumenta en al menos una unidad el orden del resto.
-/


namespace Kepler.Lambert

open Polynomial

/-- Aproximación en potencias de U ^ b con coeficientes en R.
El resto, después de dividir formalmente por U ^ (w + 1), pertenece a S. -/
theorem trunc_lambert {K : Type} [Field K] (R S : Subring K) (hrs : R ≤ S)
    {U c T : K} (huS : U ∈ S) (hc : c ∈ R) (hT : T ∈ S)
    {b n : ℕ} (hb : 0 < b) (hn : 0 < n)
    (eq : T = U ^ (b * n) * c + (U ^ (b * n) * c) * T) (w : ℕ) :
    ∃ f : Polynomial K, (∀ i, f.coeff i ∈ R) ∧
      ∃ z ∈ S, T - f.eval (U ^ b) = U ^ (w + 1) * z := by
  let a : Polynomial R := X ^ n * C ⟨c, hc⟩
  have ha : (a.map R.subtype).eval (U ^ b) = U ^ (b * n) * c := by
    simp only [a, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      eval_mul, eval_pow, eval_X, eval_C, pow_mul]
    rfl
  let v := U ^ (b * n - 1) * c
  have hv : v ∈ S := S.mul_mem (S.pow_mem huS _) (hrs hc)
  have hfactor : U ^ (b * n) * c = U * v := by
    unfold v
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.mul_pos hb hn)]
  have aux (k : ℕ) : ∃ f : Polynomial R, ∃ z ∈ S,
      T - (f.map R.subtype).eval (U ^ b) = U ^ k * z := by
    induction k with
    | zero =>
      exact ⟨0, T, hT, by simp⟩
    | succ k ih =>
      obtain ⟨f, z, hz, he⟩ := ih
      refine ⟨a + a * f, v * z, S.mul_mem hv hz, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, ha]
      conv_lhs => lhs; rw [eq]
      rw [add_sub_add_left_eq_sub, ← mul_sub, he, hfactor, pow_succ]
      ring
  obtain ⟨f, z, hz, h⟩ := aux (w + 1)
  refine ⟨f.map R.subtype, ?_, z, hz, h⟩
  intro i
  rw [coeff_map]
  exact (f.coeff i).property

end Kepler.Lambert

end ArchivoLambertTrunc

-- Lambert/Block.lean
section ArchivoLambertBlock

/-! Truncación simultánea en potencias del parámetro elevado a b. -/


open Filter Topology Kepler.Moving Polynomial
namespace Kepler.Lambert

/-- Hasta el último índice incluido, todos los exponentes principales
son múltiplos positivos de b. El resto total tiene orden mayor que el
exponente principal del primer término omitido. -/
theorem block {B : ℕ} (hB : 2 ≤ B) {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    {a b : ℕ} (hab : b < a) (hb : 2 ≤ b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)))
    (E : Subfield ℝ) [NumberField E] (L : ℕ)
    (hU : (mk fun k => t B ^ (u k / b ^ (L + 1))) ∈ S u hu) :
    let U := mk fun k => t B ^ (u k / b ^ (L + 1))
    let w := a ^ (L + 1)
    ∃ f : Polynomial H, (∀ i, f.coeff i ∈ Fr u hu E) ∧
      ∃ z ∈ S u hu, (mk fun k => ∑ j ∈ Finset.range (L + 1), term B u (k + j)) -
        f.eval (U ^ b) = U ^ (w + 1) * z := by
  intro U w
  have hb0 : 0 < b := lt_of_lt_of_le (by decide : 0 < 2) hb
  have ha0 := hb0.trans hab
  have hrs := Fr_le_S u hu E
  have one (j : ℕ) (hj : j ≤ L) :
      ∃ f : Polynomial H, (∀ i, f.coeff i ∈ Fr u hu E) ∧
        ∃ z ∈ S u hu, (mk fun k => term B u (k + j)) - f.eval (U ^ b) = U ^ (w + 1) * z := by
    obtain ⟨c, hc, _, hc'⟩ := offset_factor hB hu hp hb hlim E (Nat.le_succ_of_le hj)
    let n := a ^ j * b ^ (L - j)
    have hn : 0 < n := Nat.mul_pos (pow_pos ha0 _) (pow_pos hb0 _)
    have hd : a ^ j * b ^ (L + 1 - j) = b * n := by
      rw [Nat.succ_sub hj, pow_succ', mul_left_comm]
    rw [hd] at hc'
    have hT : (mk fun k => term B u (k + j)) ∈ S u hu := by
      obtain ⟨h, hh, he⟩ := term_scaled hB u hu hp j
      rw [he, hc']
      exact (S u hu).mul_mem ((S u hu).mul_mem ((S u hu).pow_mem hU _) (hrs hc)) hh
    have he := row_eq hB u hp j
    rw [hc'] at he
    exact trunc_lambert _ _ hrs hU hc hT hb0 hn he w
  have partial_sum (m : ℕ) (hm : m ≤ L + 1) :
      ∃ f : Polynomial H, (∀ i, f.coeff i ∈ Fr u hu E) ∧
        ∃ z ∈ S u hu, (mk fun k => ∑ j ∈ Finset.range m, term B u (k + j)) -
          f.eval (U ^ b) = U ^ (w + 1) * z := by
    induction m with
    | zero =>
      refine ⟨0, fun i => ?_, 0, (S u hu).zero_mem, ?_⟩
      · rw [coeff_zero]
        exact (Fr u hu E).zero_mem
      · simp
        rfl
    | succ m ih =>
      obtain ⟨f, hf, z, hz, hfz⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨g, hg, y, hy, hgy⟩ := one m (Nat.le_of_succ_le_succ hm)
      refine ⟨f + g, fun i => ?_, z + y, (S u hu).add_mem hz hy, ?_⟩
      · rw [coeff_add]
        exact (Fr u hu E).add_mem (hf i) (hg i)
      · have hsum : (mk fun k => ∑ j ∈ Finset.range (m + 1), term B u (k + j)) =
            (mk fun k => ∑ j ∈ Finset.range m, term B u (k + j)) +
              (mk fun k => term B u (k + m)) := by
          rw [← map_add]
          apply congrArg mk
          funext k
          exact Finset.sum_range_succ _ _
        rw [hsum, eval_add, add_sub_add_comm, hfz, hgy, mul_add]
  exact partial_sum (L + 1) le_rfl

end Kepler.Lambert

end ArchivoLambertBlock

-- Lambert/Scale.lean
section ArchivoLambertScale

/-! Decaimiento en la escala de Lambert y extracción de un índice efectivo. -/


open Filter Topology Kepler.Moving
namespace Kepler.Lambert

theorem tiny {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hu : StrictMono u) (d : ℕ) (hd : 0 < d) :
    ∀ x : H, x ∈ S u hu → |(mk fun k => (t B) ^ (u k / d)) * x| < 1 := by
  intro x hx
  have hl := Real.log_neg (t_pos hB) (t_lt_one hB)
  have hd' : 0 < (2 : ℝ) * d := by positivity
  let ε := -Real.log (t B) / (2 * d)
  have he : 0 < ε := div_pos (neg_pos.mpr hl) hd'
  have ht : 0 ≤ (mk fun k => (t B) ^ (u k / d)) :=
    Germ.coe_le.mpr (Eventually.of_forall fun _ => pow_nonneg (t_pos hB).le _)
  rw [abs_mul, abs_of_nonneg ht]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((mem_iff.mp hx) _ he) ht) ?_
  change mk (fun k => (t B) ^ (u k / d) * Real.exp (ε * (u k : ℝ))) < mk (fun _ => 1)
  apply Germ.coe_lt.mpr
  apply eventually_hyper
  filter_upwards [tendsto_atTop.mp hu.tendsto_atTop d] with k hk
  change (t B) ^ (u k / d) * Real.exp (ε * (u k : ℝ)) < 1
  have hfloor : u k < 2 * d * (u k / d) := by
    have h1 : 1 ≤ u k / d := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hk)
    have h2 := Nat.mul_le_mul_left d h1
    have h3 := Nat.lt_mul_div_succ (u k) hd
    nlinarith only [h2,h3]
  have hcast : (u k : ℝ) < 2 * (d : ℝ) * (↑(u k / d) : ℝ) := by exact_mod_cast hfloor
  have hε : ε * (u k : ℝ) < -Real.log (t B) * (↑(u k / d) : ℝ) := by
    rw [show ε = -Real.log (t B) / (2 * d) by rfl, div_mul_eq_mul_div, div_lt_iff₀ hd']
    convert mul_lt_mul_of_pos_left hcast (neg_pos.mpr hl) using 1
    ring
  rw [← Real.exp_log (t_pos hB), ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_lt_one_iff]
  linarith only [hε]

theorem germ_scale_pos {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (d : ℕ) :
    0 < mk (fun k => (t B) ^ (u k / d)) :=
  (mk_lt_iff (f := fun _ => 0) (g := fun k => (t B) ^ (u k / d))).mpr
    (Eventually.of_forall fun _ => pow_pos (t_pos hB) _)

theorem small_real {B : ℕ} (hB : 2 ≤ B) {u : ℕ → ℕ} (hu : StrictMono u) {b D L : ℕ}
    (hb : 0 < b) (hD : 0 < D) {z : ℕ → ℝ} {v : H}
    (htiny : |mk (fun k => (t B) ^ (u k / b ^ (L + 1))) * v| < 1)
    (hne : mk z ≠ 0)
    (he : mk z = mk (fun k => (t B) ^ (u k / b ^ (L + 1))) ^ (b * (D ^ 2 * (4 * b ^ L))) * v) :
    ∀ᶠ k in F, 0 < |z k| ∧ |z k| ≤ (t B) ^ (D ^ 2 * u k) := by
  let U := mk (fun k => (t B) ^ (u k / b ^ (L + 1)))
  let T := mk (fun k => (t B) ^ (D ^ 2 * u k))
  have hU : 0 < U := germ_scale_pos hB _ _
  have hpow : U ^ (b * (D ^ 2 * (4 * b ^ L))) ≤ T * U := by
    apply (mk_le_iff (f := fun k => ((t B) ^ (u k / b ^ (L + 1))) ^ (b * (D ^ 2 * (4 * b ^ L))))
      (g := fun k => (t B) ^ (D ^ 2 * u k) * (t B) ^ (u k / b ^ (L + 1)))).mpr
    filter_upwards [((hu.tendsto_atTop.eventually (eventually_ge_atTop (b ^ (L + 1)))).filter_mono
      Nat.hyperfilter_le_atTop)] with k hk
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one (t_pos hB).le (t_lt_one hB).le (precision_le hb hD hk)
  have hT : 0 ≤ T := ((mk_lt_iff (f := fun _ => 0) (g := fun k => (t B) ^ (D ^ 2 * u k))).mpr
    (Eventually.of_forall fun _ => pow_pos (t_pos hB) _)).le
  have hupper : |mk z| ≤ T := by
    rw [he, abs_mul, abs_of_pos (pow_pos hU _)]
    rw [abs_mul, abs_of_pos hU] at htiny
    exact (mul_le_mul_of_nonneg_right hpow (abs_nonneg v)).trans
      (by rw [mul_assoc]; exact mul_le_of_le_one_right hT htiny.le)
  have hpos := abs_pos.mpr hne
  rw [mk_abs_eq] at hpos hupper
  exact ((mk_lt_iff (f := fun _ => 0)).mp hpos).and (mk_le_iff.mp hupper)

theorem scale_mem {B : ℕ} (hB : 2 ≤ B) (u : ℕ → ℕ) (hu : StrictMono u) (d : ℕ) :
    (mk fun k => (t B) ^ (u k / d)) ∈ S u hu := by
  apply mem_iff.mpr
  refine slow_of_abs_le_const u hu (c := 1) ?_
  rw [abs_of_pos (germ_scale_pos hB u d)]
  exact mk_le_iff.mpr (Eventually.of_forall fun k =>
    pow_le_one₀ (t_pos hB).le (t_lt_one hB).le)

end Kepler.Lambert

end ArchivoLambertScale

-- Lambert/Auxiliary.lean
section ArchivoLambertAuxiliary

/-! Separación de las dos primeras clases y limpieza de todos los coeficientes. -/


open Filter Topology Kepler.Moving
namespace Kepler.Lambert

theorem auxiliary_raw {B : ℕ} (hB : 2 ≤ B) {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    {a b : ℕ} (hab : b < a) (hb : 2 ≤ b) (hcop : a.Coprime b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)))
    (E : Subfield ℝ) [NumberField E]
    {D L : ℕ} (hD : 0 < D) (hgap : b * (D ^ 2 * (4 * b ^ L)) < a ^ (L + 1)) :
    let U := mk fun k => t B ^ (u k / b ^ (L + 1))
    ∃ P : Fin (D * (4 * b ^ L)) → Fin (D + 1) → H, (∀ i j, P i j ∈ Fr u hu E) ∧
      let z := Kepler.Fib.evalAux P (U ^ b) (mk (tail B u))
      z ≠ 0 ∧ ∃ v ∈ S u hu, z = U ^ (b * (D ^ 2 * (4 * b ^ L))) * v := by
  let U := mk fun k => t B ^ (u k / b ^ (L + 1))
  let w := a ^ (L + 1)
  let width := 4 * b ^ L
  have hb' : 0 < b := by omega
  have ha : 0 < a := by omega
  have hU : 0 < U := germ_scale_pos hB _ _
  have huS : U ∈ S u hu := scale_mem hB u hu _
  have hwidth : 0 < width := Nat.mul_pos (by decide) (pow_pos hb' _)
  have hw : 0 < w := pow_pos ha _
  have htiny : ∀ y : H, y ∈ S u hu → |U * y| < 1 := tiny hB u hu _ (pow_pos hb' _)
  have hrs := Fr_le_S u hu E
  obtain ⟨f,hf,z,hz,hblock⟩ := block hB hu hp hab hb hlim E L huS
  obtain ⟨c,hc,hc0,he⟩ := offset_factor hB hu hp hb hlim E (L := L) (j := L + 1) le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at he
  obtain ⟨x,hx,hxi,hx0,htail⟩ := tail_scaled hB u hu hp (L + 1)
  have hm := (S u hu).mul_mem (hrs hc) hx
  have hi : (c * x)⁻¹ ∈ S u hu := by
    rw [mul_inv]
    exact (S u hu).mul_mem (inv_Fr_mem_S hc hc0) hxi
  obtain ⟨h1,h2,h3⟩ := perturb_unit hu htiny huS hm hi (mul_ne_zero hc0 hx0) hz
  have split : mk (tail B u) - (mk fun k => ∑ j ∈ Finset.range (L + 1), term B u (k + j)) =
      mk (fun k => tail B u (k + (L + 1))) := by
    rw [← map_sub]
    apply congrArg mk
    funext k
    exact tail_window hB u hu hp k (L + 1)
  have hY : mk (tail B u) - f.eval (U ^ b) = U ^ w * (c * x + U * z) := by
    rw [← sub_add_sub_cancel (mk (tail B u)) 
      (mk fun k => ∑ j ∈ Finset.range (L + 1), term B u (k + j))
      (f.eval (U ^ b)), split, htail, he, hblock]
    change U ^ w * c * x + U ^ (w + 1) * z = _
    ring
  exact noncancel (Fr u hu E) (S u hu) hrs (fun _ hx h => inv_Fr_mem_S hx h)
    htiny hU huS hb' hw hD hwidth (residue_gap hb hcop L) hgap f hf hY h1 h2 h3

/-- Un multiplicador subexponencial simultáneo deja orden y no anulación intactos. -/
theorem auxiliary {B : ℕ} (hB : 2 ≤ B) {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ i, 0 < u i)
    {a b : ℕ} (hab : b < a) (hb : 2 ≤ b) (hcop : a.Coprime b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)))
    (E : Subfield ℝ) [NumberField E]
    {D L : ℕ} (hD : 0 < D) (hgap : b * (D ^ 2 * (4 * b ^ L)) < a ^ (L + 1)) :
    let U := mk fun k => t B ^ (u k / b ^ (L + 1))
    ∃ P : Fin (D * (4 * b ^ L)) → Fin (D + 1) → H, (∀ i j, P i j ∈ R u hu E) ∧
      let z := Kepler.Fib.evalAux P (U ^ b) (mk (tail B u))
      z ≠ 0 ∧ ∃ v ∈ S u hu, z = U ^ (b * (D ^ 2 * (4 * b ^ L))) * v := by
  let U := mk fun k => t B ^ (u k / b ^ (L + 1))
  obtain ⟨P,hP,hne,v,hv,he⟩ := auxiliary_raw hB hu hp hab hb hcop hlim E hD hgap
  obtain ⟨d,hd,hd0,hdP⟩ := clear_aux hP
  let T := fun i j => d * P i j
  have exp : Kepler.Fib.evalAux T (U ^ b) (mk (tail B u)) =
      d * Kepler.Fib.evalAux P (U ^ b) (mk (tail B u)) := by
    simp only [Kepler.Fib.evalAux, T, Finset.mul_sum, mul_assoc]
  refine ⟨T,hdP,?_,d*v,mul_mem (R_le_S u hu E hd) hv,?_⟩
  · rw [exp]
    exact mul_ne_zero hd0 hne
  · rw [exp, he, mul_left_comm]

end Kepler.Lambert

end ArchivoLambertAuxiliary

-- Lambert/Specialize.lean
section ArchivoLambertSpecialize

/-! Especialización de la forma auxiliar en la base de Lambert. -/


open Filter Topology Kepler.Moving
namespace Kepler.Lambert
noncomputable section

/-- Una potencia de B limpia a la vez todos los coeficientes especializados.
La cota del grado en la primera variable da el exponente 4 D u(k). -/
theorem spec_clear {B : ℕ} (hB : 2 ≤ B) {E : Subfield ℝ} [NumberField E]
    {b L D : ℕ} {u : ℕ → ℕ}
    (v : Fin (D * (4 * b ^ L)) → Fin (D + 1) → ℕ → E)
    (hv : ∀ i j k, IsIntegral ℤ (v i j k)) (k : ℕ) (j : Fin (D + 1)) :
    IsIntegral ℤ (((B ^ (4 * (D * u k)) : ℕ) : E) * spec v ((B : E)⁻¹) u b L k j) := by
  have hB' : (B : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [spec, Finset.mul_sum]
  refine IsIntegral.sum _ fun i _ => ?_
  rw [Nat.cast_pow, mul_left_comm, ← pow_mul, ← pow_mul, ← Nat.mul_assoc _ b i.val, inv_pow,
    ← pow_sub₀ _ hB' (width_le (n := u k) i)]
  exact (hv i j k).mul ((isIntegral_natCast _).pow _)

/-- La evaluación de la forma auxiliar en los gérmenes coincide con la suma
de los coeficientes especializados por las potencias de la cola de Lambert. -/
theorem spec_eval {B : ℕ} {E : Subfield ℝ} {m D : ℕ} (v : Fin m → Fin (D + 1) → ℕ → E)
    (a : E) (u : ℕ → ℕ) (b L : ℕ) (ha : (a : ℝ) = t B)
    (P : Fin m → Fin (D + 1) → H) (hv : ∀ i j, P i j = mk (fun k => (v i j k : ℝ))) :
    mk (fun k => ∑ j, (spec v a u b L k j : ℝ) * tail B u k ^ j.val) =
      Kepler.Fib.evalAux P ((mk fun k => t B ^ (u k / b ^ (L + 1))) ^ b) (mk (tail B u)) := by
  let Z (k : ℕ) := (t B ^ (u k / b ^ (L + 1))) ^ b
  have he (k : ℕ) :
      (∑ j, (spec v a u b L k j : ℝ) * tail B u k ^ j.val) =
      ∑ i, ∑ j, (v i j k : ℝ) * (Z k) ^ i.val * (tail B u k) ^ j.val := by
    rw [Finset.sum_comm (s := Finset.univ (α := Fin m)) (t := Finset.univ (α := Fin (D + 1)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    change E.subtype (∑ i, v i j k * ((a ^ (u k / b ^ (L + 1))) ^ b) ^ i.val) * _ = _
    simp only [map_sum, map_mul, map_pow, Subfield.subtype_apply, ha, Finset.sum_mul, Z]
  let A (i : Fin m) (j : Fin (D + 1)) (k : ℕ) :=
    (v i j k : ℝ) * (Z k) ^ i.val * (tail B u k) ^ j.val
  have hsum : (fun k => ∑ j, (spec v a u b L k j : ℝ) * tail B u k ^ j.val) =
      ∑ i, ∑ j, A i j := by
    funext k
    simp only [Finset.sum_apply]
    exact he k
  rw [hsum]
  simp only [map_sum, Kepler.Fib.evalAux]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => by rw [hv]; rfl)

end
end Kepler.Lambert

end ArchivoLambertSpecialize

-- Lambert/Windows.lean
section ArchivoLambertWindows

/-! Simultaneous specialization of all the estimates and the unconditional theorem. -/


open Filter Topology Kepler.Moving
namespace Kepler.Lambert

def VentanasMoviles (B : ℕ) : Prop :=
  ∀ (u : ℕ → ℕ), StrictMono u → (∀ i, 0 < u i) →
  ∀ a b : ℕ, b < a → 2 ≤ b → a.Coprime b →
  Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b)) →
  ∀ (E : Subfield ℝ) [NumberField E],
  ∃ A : ℝ, 2 ≤ A ∧ ∀ D : ℕ, 0 < D →
  ∃ (k : ℕ) (P : Fin (D + 1) → E),
    (∀ j, IsIntegral ℤ (((B ^ (4 * (D * u k)) : ℕ) : E) * P j)) ∧
    (∀ σ : E →ₐ[ℚ] ℂ, ∑ j, ‖σ (P j)‖ ≤ A ^ (D * u k)) ∧
    let y := tail B u k
    let z := ∑ j, (P j : ℝ) * y ^ j.val
    0 < |z| ∧ |z| ≤ t B ^ (D ^ 2 * u k)

/-- All moving polynomials are specialized at a single genuine natural index
for each degree. The exponential base is chosen before that degree. -/
theorem ventanas_moviles {B : ℕ} (hB : 2 ≤ B) : VentanasMoviles B := by
  intro u hu hp a b hab hb hcop hlim E hE
  let α : E := (B : E)⁻¹
  obtain ⟨c,hc⟩ := Finite.bddAbove_range (fun σ : E →ₐ[ℚ] ℂ => ‖σ α‖)
  let C := max (Real.exp 1) c
  have hC : Real.exp 1 ≤ C := le_max_left _ _
  have hC2 : 2 ≤ C := by
    have h := Real.add_one_le_exp 1
    exact (show (2:ℝ) ≤ Real.exp 1 by linarith).trans hC
  have hα (σ : E →ₐ[ℚ] ℂ) : ‖σ α‖ ≤ C :=
    (hc (Set.mem_range_self σ)).trans (le_max_right _ _)
  refine ⟨C ^ 6,hC2.trans (le_self_pow₀ (one_le_two.trans hC2) (by decide)),?_⟩
  intro D hD
  obtain ⟨L,hgap⟩ := choose_length hab hb D
  obtain ⟨P,hP,hne,z,hz,he⟩ := auxiliary hB hu hp hab hb hcop hlim E hD hgap
  have reps := fun i j => mem_R_iff.mp (hP i j)
  choose v hv hi hslow using reps
  have hmass := mass_eval (b := b) (L := L) hu hD α hC hα v hslow
  let Z (k : ℕ) := ∑ j, (spec v α u b L k j : ℝ) * tail B u k ^ j.val
  have hZ : mk Z = Kepler.Fib.evalAux P
      ((mk fun k => t B ^ (u k / b ^ (L + 1))) ^ b) (mk (tail B u)) :=
    spec_eval (B := B) v α u b L (by simp [α,t]) P hv
  have hb' : 0 < b := by omega
  have hs := small_real hB (z := Z) (L := L) hb' hD
    (tiny hB u hu _ (pow_pos hb' _) z hz) (hZ ▸ hne) (hZ.trans he) (hu := hu)
  obtain ⟨k,h1,h2⟩ := (hmass.and hs).exists
  exact ⟨k,spec v α u b L k,spec_clear hB (u := u) (b := b) (L := L) v hi k,h1,h2⟩

end Kepler.Lambert

end ArchivoLambertWindows

-- Lambert/Prefix.lean
section ArchivoLambertPrefix

/-!
# Denominador del prefijo de Lambert

Se usa el producto bruto de los denominadores de los primeros k términos.
El único factor adicional que exige la integralidad de la cola depende
del valor de la serie, pero no de la ventana ni del grado del auxiliar.
-/


open Filter Topology Kepler.Moving
namespace Kepler.Lambert

def prefixDen (B : ℕ) (u : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, (B ^ u i - 1)

theorem prefixDen_pos {B : ℕ} (hB : 2 ≤ B) {u : ℕ → ℕ} (hu : ∀ i, 0 < u i) (k : ℕ) :
    0 < prefixDen B u k := by
  apply Finset.prod_pos
  intro i _
  exact Nat.sub_pos_of_lt (one_lt_pow₀ (show 1 < B by omega) (hu i).ne')

theorem prefixDen_le (B : ℕ) (u : ℕ → ℕ) (k : ℕ) :
    prefixDen B u k ≤ B ^ (∑ i ∈ Finset.range k, u i) := by
  induction k with
  | zero => simp [prefixDen]
  | succ k ih =>
    unfold prefixDen at *
    rw [Finset.prod_range_succ, Finset.sum_range_succ, pow_add]
    exact Nat.mul_le_mul ih (Nat.sub_le _ _)

/-- Cada denominador individual divide el producto del prefijo. -/
theorem prefixDen_integral {B : ℕ} (hB : 2 ≤ B) {E : Type} [Field E] [CharZero E]
    {u : ℕ → ℕ} (hu : ∀ i, 0 < u i) (k : ℕ) :
    IsIntegral ℤ ((prefixDen B u k : E) * ∑ i ∈ Finset.range k, 1 / ((B : E) ^ u i - 1)) := by
  rw [Finset.mul_sum]
  apply IsIntegral.sum
  intro i hi
  have hpos : 1 < B ^ u i := one_lt_pow₀ (show 1 < B by omega) (hu i).ne'
  have hcast : ((B ^ u i - 1 : ℕ) : E) = (B : E) ^ u i - 1 := by
    rw [Nat.cast_sub hpos.le, Nat.cast_pow, Nat.cast_one]
  have hnz : ((B ^ u i - 1 : ℕ) : E) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hpos).ne'
  obtain ⟨m, hm⟩ : (B ^ u i - 1) ∣ prefixDen B u k :=
    Finset.dvd_prod_of_mem (fun j => B ^ u j - 1) hi
  rw [hm, Nat.cast_mul, ← hcast, one_div, mul_right_comm, mul_inv_cancel₀ hnz, one_mul]
  exact isIntegral_natCast m

theorem denominador_fijo {B : ℕ} (hB : 2 ≤ B) {E : Type} [Field E] [NumberField E]
    {u : ℕ → ℕ} (hu : ∀ i, 0 < u i) (s : E) :
    ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ,
      IsIntegral ℤ (((d * prefixDen B u k : ℕ) : E) * cola B u s k) := by
  obtain ⟨d, hd, h⟩ := Kepler.Fib.clear_finite (fun _ : Unit => s)
  have hs : IsIntegral ℤ ((d : E) * s) := h ()
  refine ⟨d, hd, fun k => ?_⟩
  rw [Nat.cast_mul, cola, mul_sub, mul_right_comm, mul_assoc (d : E) (prefixDen B u k : E)]
  exact (hs.mul (isIntegral_natCast _)).sub
    ((isIntegral_natCast d).mul (prefixDen_integral hB hu k))

/-- Si la razón límite es mayor que uno, el costo de limpiar el prefijo
a grado D es a lo sumo exponencial en D por el índice actual. -/
theorem costo_prefijo {B : ℕ} (hB : 2 ≤ B) {u : ℕ → ℕ} (hu : ∀ i, 0 < u i)
    {r : ℝ} (hr : 1 < r)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 r)) (d : ℕ) :
    ∃ R : ℝ, 2 ≤ R ∧ ∀ k D : ℕ,
      ((d * prefixDen B u k : ℕ) : ℝ) ^ D ≤ R ^ (D * u k) := by
  obtain ⟨C, hC⟩ := Kepler.Plan.masa_prefijo hu hr hlim
  let R := max 2 (d : ℝ) * (B : ℝ) ^ C
  have h1 : 1 ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hR : 2 ≤ R := (le_max_left (2 : ℝ) (d : ℝ)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1))
  refine ⟨R, hR, fun k D => ?_⟩
  have hd : (d : ℝ) ≤ max 2 (d : ℝ) ^ (u k) :=
    (le_max_right _ _).trans (le_self_pow₀ (one_le_two.trans (le_max_left _ _)) (hu k).ne')
  have hp : (prefixDen B u k : ℝ) ≤ ((B : ℝ) ^ C) ^ (u k) := by
    rw [← pow_mul]
    exact_mod_cast (prefixDen_le B u k).trans (Nat.pow_le_pow_right (by omega) (hC k))
  rw [Nat.mul_comm D, pow_mul, Nat.cast_mul]
  apply pow_le_pow_left₀ (by positivity)
  unfold R
  rw [mul_pow]
  exact mul_le_mul hd hp (by positivity) (by positivity)

end Kepler.Lambert

end ArchivoLambertPrefix

-- Lambert/Norm.lean
section ArchivoLambertNorm

/-! Prueba por la norma en el cuerpo generado por la suma. -/


open Filter Topology
namespace Kepler.Lambert

theorem campo_suma (S : ℝ) (hs : IsAlgebraic ℚ S) :
    ∃ E : Subfield ℝ, NumberField E ∧ S ∈ E := by
  let F := IntermediateField.adjoin ℚ ({S} : Set ℝ)
  have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hs.isIntegral
  have hF : NumberField F := {}
  exact ⟨F.toSubfield, hF, IntermediateField.mem_adjoin_simple_self ℚ S⟩

/-- Cada inmersión fija el prefijo racional de la suma. -/
theorem conjugados_cola {B : ℕ} (hB : 2 ≤ B) {E : Type} [Field E] [NumberField E]
    {u : ℕ → ℕ} (hu : StrictMono u) (hp : ∀ i, 0 < u i) (s : E) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ : E →ₐ[ℚ] ℂ) (k : ℕ), ‖σ (cola B u s k)‖ ≤ C := by
  let S := ∑' i, 1 / ((B : ℝ) ^ u i - 1)
  let A (σ : E →ₐ[ℚ] ℂ) := ‖σ s‖ + S
  obtain ⟨b, hb⟩ := Finite.bddAbove_range A
  refine ⟨max 1 b, le_max_left _ _, fun σ k => ?_⟩
  have hA : A σ ≤ max 1 b := (hb (Set.mem_range_self σ)).trans (le_max_right _ _)
  have hpre : ‖σ (∑ i ∈ Finset.range k, 1 / ((B : E) ^ u i - 1))‖ ≤ S := by
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ i ∈ Finset.range k, 1 / ((B : ℝ) ^ u i - 1)) ?_
      ((series_summable hB hu hp).sum_le_tsum _ fun i _ => term_nonneg hB u hp i)
    apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : σ (1 / ((B : E) ^ u i - 1)) = ((1 / ((B : ℝ) ^ u i - 1) : ℝ) : ℂ) := by
      simp
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (term_nonneg hB u hp i)
  rw [cola, map_sub]
  exact ((norm_sub_le _ _).trans (add_le_add_right hpre _)).trans hA

/-- La ganancia cuadrática del auxiliar domina el costo de todos los conjugados. -/
theorem lambert_rational_limit {B : ℕ} (hB : 2 ≤ B)
    (u : ℕ → ℕ) (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (a b : ℕ) (hab : b < a) (hb : 2 ≤ b) (hcop : a.Coprime b)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 ((a : ℝ) / b))) :
    Transcendental ℚ (∑' k, 1 / ((B : ℝ) ^ u k - 1)) := by
  intro halg
  let S := ∑' k, 1 / ((B : ℝ) ^ u k - 1)
  obtain ⟨E, hE, hs⟩ := campo_suma S halg
  let _ : NumberField E := hE
  let s : E := ⟨S, hs⟩
  obtain ⟨d, hd, hden⟩ := denominador_fijo hB hu s
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hr : 1 < (a : ℝ) / b := by
    rw [one_lt_div hb']
    exact_mod_cast hab
  obtain ⟨A,hA,hwin⟩ := ventanas_moviles hB u hmono hu a b hab hb hcop hlim E
  obtain ⟨R₀,hR₀,hcost⟩ := costo_prefijo hB hu hr hlim d
  obtain ⟨C,_,hconj⟩ := conjugados_cola hB hmono hu s
  let R := max A (max R₀ (max C (B : ℝ)))
  have hAR : A ≤ R := le_max_left _ _
  have h₀R : R₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hCR : C ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hBR : (B : ℝ) ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hR := hA.trans hAR
  have hR₁ := one_le_two.trans hR
  -- El mismo criterio de elección de grado que en norm_gap.
  let c := 10 + 14 * Module.finrank ℚ E
  have ht := (one_lt_inv₀ (t_pos hB)).mpr (t_lt_one hB)
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt R ht
  let D := p * c + 1
  have hD : 0 < D := Nat.succ_pos _
  obtain ⟨k,P,hP,hcoeff,hreal⟩ := hwin D hD
  let y := cola B u s k
  let z : E := ∑ j, P j * y ^ j.val
  let M := B ^ (4 * (D * u k)) * (d * prefixDen B u k) ^ D
  have hzreal : (z : ℝ) = ∑ j, (P j : ℝ) *
      (cola B u S k) ^ j.val := by
    change E.subtype (∑ j, P j * y ^ j.val) = _
    simp only [y, cola, map_sum, map_mul, map_pow, map_div₀, map_sub, map_one, map_natCast]
    rfl
  have hz : 0 < |(z : ℝ)| := by rw [hzreal]; exact hreal.1
  have hsmall : |(z : ℝ)| ≤ t B ^ (D ^ 2 * u k) := by rw [hzreal]; exact hreal.2
  have hM : 0 < M := Nat.mul_pos (pow_pos (by omega) _)
    (pow_pos (Nat.mul_pos hd (prefixDen_pos hB hu k)) _)
  have hi : IsIntegral ℤ ((M : E) * z) := by
    have hi' := Kepler.Fib.clear_eval (fun (_ : Fin 1) j => P j)
      (a := B ^ (4 * (D * u k))) (fun _ j => hP j)
      (isIntegral_one (R := ℤ) (B := E)) (hden k)
    simp only [Kepler.Fib.evalAux, Fin.sum_univ_one, one_pow, mul_one] at hi'
    simpa only [M, Nat.cast_mul, Nat.cast_pow] using hi'
  have hnz : z ≠ 0 := fun h => (abs_pos.mp hz) (congrArg (fun v : E => (v : ℝ)) h)
  let n := D * u k
  have hn : 0 < n := Nat.mul_pos hD (hu k)
  have hm : (M : ℝ) ≤ R ^ (10 * n) := by
    unfold M
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have hc := (hcost k D).trans (pow_le_pow_left₀ (zero_le_two.trans hR₀) h₀R n)
    have hbR := pow_le_pow_left₀ (Nat.cast_nonneg B) hBR (4 * n)
    refine (mul_le_mul hbR hc (by positivity) (pow_nonneg (zero_le_two.trans hR) _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hR₁ (by omega)
  have hσ (σ : E →ₐ[ℚ] ℂ) : ‖σ z‖ ≤ R ^ (4 * n) :=
    Kepler.Plan.cota_evaluacion (Nat.le_mul_of_pos_right D (hu k)) P y σ hR₁
      ((hconj σ k).trans hCR)
      ((hcoeff σ).trans (pow_le_pow_left₀ (zero_le_two.trans hA) hAR n))
  have hlo := Kepler.Fib.norm_split hM hi hnz (one_le_two.trans hR) n hm hσ
  have hlt : R ^ (c * n) < ((t B)⁻¹) ^ (D ^ 2 * u k) := by
    calc
      _ ≤ (((t B)⁻¹) ^ p) ^ (c * n) := pow_le_pow_left₀ (zero_le_two.trans hR) hp.le _
      _ < ((t B)⁻¹) ^ (D * n) := by
        rw [← pow_mul, ← Nat.mul_assoc]
        exact pow_lt_pow_right₀ ht (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hn)
      _ = _ := by rw [pow_two D, Nat.mul_assoc D D]
  have hl : 1 < |(z : ℝ)| * ((t B)⁻¹) ^ (D ^ 2 * u k) :=
    lt_of_le_of_lt hlo (mul_lt_mul_of_pos_left hlt hz)
  rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos (t_pos hB) _), one_mul] at hl
  exact (not_lt.mpr hsmall) hl

end Kepler.Lambert

end ArchivoLambertNorm

-- Lambert/Main.lean
section ArchivoLambertMain

/-! # Razón límite expresada como un racional -/


open Filter Topology

/-- La subserie de Lambert es trascendente si la razón límite
de los índices es racional, mayor que uno y no entera. -/
theorem lambert_noninteger_ratio (B : ℕ) (hB : 2 ≤ B) (u : ℕ → ℕ)
    (hmono : StrictMono u) (hu : ∀ i, 0 < u i)
    (r : ℚ) (hr : 1 < r) (hn : ¬ ∃ z : ℤ, (z : ℚ) = r)
    (hlim : Tendsto (fun k => (u (k + 1) : ℝ) / u k) atTop (𝓝 (r : ℝ))) :
    Transcendental ℚ (∑' k, 1 / ((B : ℝ) ^ (u k) - 1)) := by
  have hd := r.den_pos
  have hb : 2 ≤ r.den := by
    by_contra h
    have he : r.den = 1 := by omega
    exact hn ⟨r.num, by simpa [he] using r.num_div_den⟩
  have hnum : 0 ≤ r.num := Rat.num_nonneg.mpr (zero_le_one.trans hr.le)
  have hq : (r.num.natAbs : ℚ) / r.den = r := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hnum, Rat.num_div_den]
  have hab : r.den < r.num.natAbs := by
    rw [← hq, one_lt_div (Nat.cast_pos.mpr hd)] at hr
    exact_mod_cast hr
  have heq : (r.num.natAbs : ℝ) / r.den = (r : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun q : ℚ => (q : ℝ)) hq
  apply Kepler.Lambert.lambert_rational_limit hB u hmono hu r.num.natAbs r.den hab hb r.reduced
  rwa [heq]

end ArchivoLambertMain

#check Kepler.Lambert.series_summable
#print axioms Kepler.Lambert.series_summable

#check Kepler.Lambert.ventanas_moviles
#print axioms Kepler.Lambert.ventanas_moviles

#check Kepler.Lambert.lambert_rational_limit
#print axioms Kepler.Lambert.lambert_rational_limit

#check lambert_noninteger_ratio
#print axioms lambert_noninteger_ratio
