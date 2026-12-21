module
public import Jose.Measure
public import Jose.Mean
public import Jose.Indep
public import Jose.Ratio
public import Jose.Universal

@[expose] public section

/-!
# Algebraic independence of Josephus generating functions for all elimination steps

The step and the order of differentiation are both unrestricted. A single
integer base is used throughout any one algebraic independence assertion.
-/
noncomputable section
namespace Jose
open Filter Topology

abbrev Step := {p : ℕ // 2 ≤ p}

/-- Ordinary generating function, zero-based survivor positions. -/
def generating (p : ℕ) (z : ℝ) : ℝ := ∑' n, (J p n : ℝ) * z^n

def jet (B : ℕ) (i : Step × ℕ) : ℝ :=
  iteratedDeriv i.2 (generating i.1.val) (1 / (B : ℝ))

/-- Each group can also contain a degree-zero indicator and arbitrary other
distinct polynomial degrees. -/
theorem josephus_weights {σ : Type} (g : σ → Step) (W : σ → Polynomial ℚ)
    (c : σ → ℚ) (hw : ∀ j, W j ≠ 0)
    (hd : ∀ j l, g j = g l → (W j).natDegree = (W l).natDegree → j = l)
    (B : ℕ) (hB : 2 ≤ B) :
    Bound (fun j => (c j : ℝ) + ∑' k, (↑((W j).eval (u (g j).val k : ℚ) : ℚ) : ℝ) *
      (1/(B:ℝ)) ^ (u (g j).val k)) := by
  refine ratio_bound (fun p : Step => u p.val)
    (fun p => (p.val : ℝ) / ((p.val : ℝ) - 1))
    (fun p => u_strictMono p.property) ?_ (fun p => u_ratio p.property) ?_
    g W c hw hd B hB
  · intro p
    have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property
    exact (one_lt_div (by linarith : 0 < (p.val : ℝ) - 1)).mpr (by linarith)
  · intro p q hpq
    exact ratios_independent p.property q.property (fun he => hpq (Subtype.ext he))

theorem josephus_bound (B : ℕ) (hB : 2 ≤ B) : Bound (jet B) := by
  choose c W hdeg hval using fun i : Step × ℕ =>
    josephus_transfer i.1.val B i.2 i.1.property hB
  have hw (i : Step × ℕ) : W i ≠ 0 := by
    intro hz
    have := hdeg i
    simp [hz] at this
  have hd (i j : Step × ℕ) (h : i.1 = j.1)
      (h' : (W i).natDegree = (W j).natDegree) : i = j := by
    rw [hdeg, hdeg] at h'
    exact Prod.ext h (Nat.succ.inj h')
  have e : jet B = fun j : Step × ℕ =>
      (c j : ℝ) + ∑' k, (↑((W j).eval (u j.1.val k : ℚ) : ℚ) : ℝ) *
        (1/(B:ℝ)) ^ (u j.1.val k) := funext hval
  rw [e]
  exact josephus_weights Prod.fst W c hw hd B hB

/-- The simultaneous assertion for the full family of values and derivatives. -/
theorem josephus_independent (B : ℕ) (hB : 2 ≤ B) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i : Step × ℕ =>
        ((iteratedDeriv i.2 (generating i.1.val) (1 / (B : ℝ)) : ℝ) : ℂ)) := by
  exact indep_complex (indep_of_bound _ (josephus_bound B hB))

/-- One additional Liouville number, chosen arbitrarily. -/
theorem josephus_with_liouville (B : ℕ) (hB : 2 ≤ B) (y : ℝ) (hy : Liouville y) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i : Option (Step × ℕ) => ((Option.elim i y (jet B) : ℝ) : ℂ)) := by
  exact indep_complex (indep_liouville _ (josephus_bound B hB) y hy)

/-- Expected seats for a common geometric law with success probability one half. -/
theorem means_independent :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun p : Step => (mean p.val : ℂ)) := by
  have h := (josephus_independent 2 (by decide)).comp (fun p : Step => (p, 0))
    (fun _ _ e => congrArg Prod.fst e)
  simpa only [Function.comp_def, mean_eq, Nat.cast_ofNat] using! h

end Jose
