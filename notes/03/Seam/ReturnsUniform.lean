module

public import V2.Offsets
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Retornos uniformes de una relación finita
Si un término marcado no puede cancelarse solo, algún otro exponente debe
quedar a distancia acotada del suyo. Los bloques con exponentes menores
pueden anularse exactamente. Los retiramos de manera inductiva.
-/

@[expose] public section
open Filter Topology

namespace Seam

private theorem gap_infty (v : ℕ → ℕ)
    (hv : ¬ ∃ d, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), v n = d) :
    Tendsto v (hyperfilter ℕ) atTop := by
  apply tendsto_atTop.mpr
  intro b
  by_contra hb
  have low : ∃ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ d ∈ Finset.range b, v n = d := by
    apply (not_eventually.mp hb).mono
    intro n hn
    exact ⟨v n, Finset.mem_range.mpr (lt_of_not_ge hn), rfl⟩
  obtain ⟨d, _, hd⟩ := (frequently_exists_finset _).mp low
  exact hv ⟨d, Ultrafilter.frequently_iff_eventually.mp hd⟩

/-- Las cancelaciones del bloque mínimo sobreviven al límite y son exactas. -/
private theorem return_induction {α : ℂ} (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (e : ℕ → ℕ → ℕ) (c : ℕ → ℂ) (hc : c 0 ≠ 0)
    (I : Finset ℕ) (h0 : 0 ∈ I)
    (hs : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∑ i ∈ I, c i * α ^ e n i = 0)
    (hbad : ∀ n i, i ∈ I → i ≠ 0 →
      ¬(e n i ≤ e n 0 + n ∧ e n 0 ≤ e n i + n)) : False := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    have hmin : ∃ᶠ n in (hyperfilter ℕ : Filter ℕ),
        ∃ j ∈ I, ∀ i ∈ I, e n j ≤ e n i :=
      (Eventually.of_forall fun n => I.exists_min_image (e n) ⟨0, h0⟩).frequently
    obtain ⟨j, hj, hjm⟩ := (frequently_exists_finset I).mp hmin
    have hle := Ultrafilter.frequently_iff_eventually.mp hjm
    let v (i n : ℕ) := e n i - e n j
    let P (i : ℕ) := ∃ d, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), v i n = d
    let D (i : ℕ) := if h : P i then Classical.choose h else 0
    have hD (i : ℕ) (hi : P i) :
        ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), v i n = D i := by
      simp only [D, dite_eq_left hi]
      exact Classical.choose_spec hi
    have hjP : P j := ⟨0, Eventually.of_forall fun _ => Nat.sub_self _⟩
    have hscale : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ i ∈ I,
        c i * α ^ v i n * α ^ e n j = c i * α ^ e n i := by
      filter_upwards [hle] with n hn
      intro i hi
      rw [mul_assoc, ← pow_add, show v i n + e n j = e n i from Nat.sub_add_cancel (hn i hi)]
    have hs' : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
        ∑ i ∈ I, c i * α ^ v i n = 0 := by
      filter_upwards [hscale, hs] with n hsn hn
      apply mul_right_cancel₀ (pow_ne_zero (e n j) ha0)
      rw [zero_mul, Finset.sum_mul, Finset.sum_congr rfl hsn, hn]
    let w (i : ℕ) := if P i then c i * α ^ D i else 0
    have hlim (i : ℕ) (_hi : i ∈ I) :
        Tendsto (fun n => c i * α ^ v i n) (hyperfilter ℕ) (𝓝 (w i)) := by
      by_cases hi : P i
      · simp only [w, ite_eq_left hi]
        apply tendsto_const_nhds.congr'
        filter_upwards [hD i hi] with n hn
        rw [hn]
      · simp only [w, ite_eq_right hi]
        simpa only [Function.comp_apply, mul_zero] using
          (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha1).comp
            (gap_infty (v i) hi)).const_mul (c i))
    have hzero : ∑ i ∈ I, w i = 0 := by
      apply tendsto_nhds_unique (tendsto_finsetSum I hlim)
      exact tendsto_const_nhds.congr' (hs'.mono (fun _ h => h.symm))
    have hsep : ¬ P 0 := by
      intro hP
      apply (mul_ne_zero hc (pow_ne_zero (D 0) ha0))
      have hsingle : ∑ i ∈ I, w i = w 0 := by
        apply Finset.sum_eq_single_of_mem 0 h0
        intro i hi hi0
        have hnot : ¬ P i := by
          intro hpi
          have hbig := (eventually_ge_atTop (D 0 + D i)).filter_mono Nat.hyperfilter_le_atTop
          obtain ⟨n, hn, hlo, hDi, hD0⟩ :=
            (hbig.and (hle.and ((hD i hpi).and (hD 0 hP)))).exists
          apply hbad n i hi hi0
          unfold v at hDi hD0
          have := hlo 0 h0
          have := hlo i hi
          omega
        simp only [w, ite_eq_right hnot]
      rw [hsingle] at hzero
      simpa only [w, ite_eq_left hP] using hzero
    let J := I.filter (fun i => ¬ P i)
    have hsub : J ⊂ I := Finset.filter_ssubset.mpr ⟨j, hj, not_not.mpr hjP⟩
    apply ih J hsub (Finset.mem_filter.mpr ⟨h0, hsep⟩) _
      (fun n i hi => hbad n i (Finset.mem_filter.mp hi).1)
    have hblock : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ i ∈ I.filter P, v i n = D i :=
      (eventually_all_finset _).mpr (fun i hi => hD i (Finset.mem_filter.mp hi).2)
    filter_upwards [hs, hscale, hblock] with n he hsn hg
    have hpart : ∑ i ∈ I.filter P, c i * α ^ e n i = 0 := by
      calc
        _ = ∑ i ∈ I.filter P, c i * α ^ D i * α ^ e n j := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← hg i hi, hsn i (Finset.mem_filter.mp hi).1]
        _ = 0 := by
          rw [← Finset.sum_mul, Finset.sum_filter]
          exact (congrArg (fun z : ℂ => z * α ^ e n j) hzero).trans (zero_mul _)
    have ht := I.sum_filter_add_sum_filter_not P (fun i => c i * α ^ e n i)
    rw [hpart, zero_add, he] at ht
    exact ht

/-- La constante sólo depende de la base y los coeficientes, no de los exponentes. -/
theorem uniform_return {α : ℂ} (ha0 : α ≠ 0) (ha1 : ‖α‖ < 1)
    (I : Finset ℕ) (c : ℕ → ℂ) (h0 : 0 ∈ I) (hc : c 0 ≠ 0) :
    ∃ C : ℕ, ∀ e : ℕ → ℕ, (∑ i ∈ I, c i * α ^ e i) = 0 →
      ∃ i ∈ I, i ≠ 0 ∧ e i ≤ e 0 + C ∧ e 0 ≤ e i + C := by
  by_contra h
  have hfail (C : ℕ) : ∃ e : ℕ → ℕ, (∑ i ∈ I, c i * α ^ e i) = 0 ∧
      ∀ i, i ∈ I → i ≠ 0 → ¬(e i ≤ e 0 + C ∧ e 0 ≤ e i + C) := by
    by_contra hn
    apply h
    refine ⟨C, fun e he => ?_⟩
    by_contra hne
    exact hn ⟨e, he, fun i hi hi0 hwi => hne ⟨i, hi, hi0, hwi⟩⟩
  choose e he he' using hfail
  exact return_induction ha0 ha1 e c hc I h0 (Eventually.of_forall he) he'

end Seam
