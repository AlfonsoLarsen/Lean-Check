module

public import Seam.JumpsReal

/-! # Determinismo finito y contradicción por divisibilidad -/

@[expose] public section

open Filter Topology
namespace Seam

theorem defect_bound {a b L : ℕ} {u : ℕ → ℕ}
    (hb : 2 ≤ b) (hab : b < a) (hu : ∀ k, 0 < u k)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    (hjump : ∃ C : ℝ, ∀ᶠ k in atTop, ∃ i, 1 ≤ i ∧ i ≤ L ∧
      |(u (k+i):ℝ) - ((a:ℝ)/b)^i * (u k:ℝ)| ≤ C) :
    ∃ M : ℕ, ∀ᶠ k in atTop, defect a b u k ∈ Set.Icc (-(M:ℤ)) M := by
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : 1 < (a:ℝ)/b := by
    rw [lt_div_iff₀ hb', one_mul]
    exact Nat.cast_lt.mpr hab
  obtain ⟨B,hB⟩ := jump_step_bound hu hr hlim hjump
  obtain ⟨M,hM⟩ := exists_nat_gt ((b:ℝ)*B)
  refine ⟨M, ?_⟩
  filter_upwards [hB] with k hk
  have h : |(defect a b u k : ℝ)| ≤ (M:ℝ) := by
    have he : (defect a b u k : ℝ) =
        (b:ℝ) * ((u (k+1):ℝ) - ((a:ℝ)/b) * (u k:ℝ)) := by
      unfold defect
      push_cast
      field_simp
    rw [he, abs_mul, abs_of_pos hb']
    exact (mul_le_mul_of_nonneg_left hk hb'.le).trans hM.le
  rw [Set.mem_Icc]
  exact_mod_cast abs_le.mp h

/-- Dos ventanas iguales después del umbral fuerzan colas idénticas. -/
theorem repeat_of_determinism {L : ℕ} {e : ℕ → ℤ}
    (hL : 1 ≤ L)
    (hbd : ∃ M : ℕ, ∀ᶠ k in atTop, e k ∈ Set.Icc (-(M:ℤ)) M)
    (hdet : ∃ N : ℕ, ∀ k l, N ≤ k → N ≤ l →
      (∀ j, j+1 < L → e (k+j) = e (l+j)) →
      e (k+(L-1)) = e (l+(L-1))) :
    ∃ k l, k < l ∧ ∀ n, e (k+n) = e (l+n) := by
  obtain ⟨N,hN⟩ := hdet
  obtain ⟨M,hM⟩ := hbd
  obtain ⟨R,hR⟩ := eventually_atTop.mp hM
  let T := max N R
  have hNT := le_max_left N R
  have hRT := le_max_right N R
  let word (k : ℕ) (j : Fin (L-1)) : Set.Icc (-(M:ℤ)) M :=
    ⟨e (T + k + j.val), hR _ (hRT.trans (by unfold T; omega))⟩
  obtain ⟨v,w,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite word
  have hrep : ∃ x y, x < y ∧ word x = word y := by
    rcases lt_or_gt_of_ne hne with hv|hw
    · exact ⟨v,w,hv,he⟩
    · exact ⟨w,v,hw,he.symm⟩
  obtain ⟨x,y,hxy,hword⟩ := hrep
  refine ⟨T+x,T+y,by omega,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < L-1
    · exact congrArg Subtype.val (congrFun hword ⟨n,hn⟩)
    · let i := n - (L-1)
      have hi : i+(L-1)=n := by unfold i; omega
      have hw : ∀ j, j+1 < L → e (T+x+i+j) = e (T+y+i+j) := by
        intro j hj
        rw [Nat.add_assoc (T+x), Nat.add_assoc (T+y)]
        exact ih (i+j) (by omega)
      have hk : N ≤ T+x+i := by unfold T; omega
      have hl : N ≤ T+y+i := by unfold T; omega
      have hfinal := hN _ _ hk hl hw
      rwa [Nat.add_assoc (T+x), Nat.add_assoc (T+y), hi] at hfinal

theorem no_repeat_defects {a b : ℕ} {u : ℕ → ℕ}
    (hb : 2 ≤ b) (hcop : a.Coprime b) (hmono : StrictMono u)
    (hrep : ∃ k l, k < l ∧ ∀ n, defect a b u (k+n) = defect a b u (l+n)) : False := by
  obtain ⟨k,l,hkl,h⟩ := hrep
  let v (n : ℕ) := u (l+n) - u (k+n)
  have hv (n : ℕ) : 0 < v n := Nat.sub_pos_of_lt (hmono (by omega))
  have he (n : ℕ) : b * v (n+1) = a * v n := by
    have hn := h n
    unfold defect at hn
    have hh : (b:ℤ) * (v (n+1) : ℤ) = (a:ℤ) * (v n:ℤ) := by
      unfold v
      rw [Nat.cast_sub (hmono.monotone (by omega)), Nat.cast_sub (hmono.monotone (by omega)),
        ← Nat.add_assoc l n, ← Nat.add_assoc k n]
      linarith only [hn]
    exact_mod_cast hh
  have hpow (n : ℕ) : b^n * v n = a^n * v 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, he, mul_left_comm, ih, ← mul_assoc, ← pow_succ']
  have hd : b^(v 0) ∣ v 0 := by
    apply ((hcop.symm.pow_left _).pow_right (v 0)).dvd_of_dvd_mul_left
    exact ⟨v (v 0), (hpow (v 0)).symm⟩
  have hlt : v 0 < b^(v 0) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb _)
  exact (not_lt_of_ge (Nat.le_of_dvd (hv 0) hd)) hlt

/-- Si el límite de cocientes es racional no entero, los retornos cortos
son incompatibles con una ley determinista de memoria finita para los defectos. -/
theorem jumps_false {a b L : ℕ} {u : ℕ → ℕ}
    (hb : 2 ≤ b) (hab : b < a) (hcop : a.Coprime b)
    (hmono : StrictMono u) (hu : ∀ k, 0 < u k)
    (hlim : Tendsto (fun k => (u (k+1) : ℝ) / u k) atTop (𝓝 ((a:ℝ)/b)))
    (hL : 1 ≤ L)
    (hjump : ∃ C : ℝ, ∀ᶠ k in atTop, ∃ i, 1 ≤ i ∧ i ≤ L ∧
      |(u (k+i):ℝ) - ((a:ℝ)/b)^i * (u k:ℝ)| ≤ C)
    (hdet : ∃ N : ℕ, ∀ k l, N ≤ k → N ≤ l →
      (∀ j, j+1 < L → defect a b u (k+j) = defect a b u (l+j)) →
      defect a b u (k+(L-1)) = defect a b u (l+(L-1))) : False :=
  no_repeat_defects hb hcop hmono
    (repeat_of_determinism hL (defect_bound hb hab hu hlim hjump) hdet)

end Seam
