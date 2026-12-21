module
public import Mathlib
public import DecimalIsolation

@[expose] public section


/-!
# Isolating the leading monomial of the decimal pair

The letters A, B, E denote exponent lists for the integer stream and
the odd- and even-width square streams. I and J count constant choices.
The weight equation is over the reals and the lexicographic order gives
priority to the degree in the square stream. L is a common shift.
-/

namespace DigitalSeam

theorem separate_axes {x y z w : ℕ}
    (he : (x : ℝ) + 2 * Real.sqrt 10 * y = (z : ℝ) + 2 * Real.sqrt 10 * w) :
    x = z ∧ y = w := by
  have hi : Irrational (Real.sqrt 10) := by norm_num
  have hy : y = w := by
    by_contra hne
    have hnt : (2 : ℤ) * ((y : ℤ) - w) ≠ 0 := by omega
    apply (hi.mul_intCast hnt).ne_int ((z : ℤ) - x)
    push_cast
    linarith
  subst w
  exact ⟨by exact_mod_cast (add_right_cancel he), rfl⟩

private lemma hit_row (L v : ℕ) (a : List ℕ) (hL : 0 < L)
    (hl : a.length ≤ v) (hw : weight a = row L v) :
    a.length = v ∧ a.Perm ((List.range v).map (fun j => L+j)) := by
  cases L with
  | zero => omega
  | succ p =>
    apply And.right (a := (0 : ℕ) = 0)
    apply decimal_isolation (D := 0) (m := 1) a (by positivity) (by decide)
      (by decide) (by decide) hl
    simpa only [zero_add, one_mul, row, weight] using hw.symm

/-- A contributor of no greater lexicographic degree which hits the
marked real weight uses all of both degrees and exactly the two marked
sets of exponents. No constant or even-width square is available. -/
theorem decimal_pair_isolation
    (A B E : List ℕ) (L c a I J : ℕ) (hL : 0 < L)
    (hlex : Prod.Lex (· < ·) (· ≤ ·)
      (B.length + E.length + J, A.length + I) (c, a))
    (he : (weight A : ℝ) + 2 * weight E + 2 * Real.sqrt 10 * weight B =
      (row L a : ℝ) + 2 * Real.sqrt 10 * row L c) :
    B.Perm ((List.range c).map (fun j => L+j)) ∧
    A.Perm ((List.range a).map (fun j => L+j)) ∧
    E = [] ∧ I = 0 ∧ J = 0 := by
  have eqs : weight A + 2 * weight E = row L a ∧ weight B = row L c := by
    apply separate_axes
    push_cast
    exact he
  rw [Prod.lex_def] at hlex
  dsimp only at hlex
  obtain ⟨hB, hpB⟩ := hit_row L c B hL (by omega) eqs.2
  have hempty : E = [] := List.length_eq_zero_iff.mp (by omega)
  have hw : weight A = row L a := by simpa [hempty, weight] using eqs.1
  obtain ⟨hA, hpA⟩ := hit_row L a A hL (by omega) hw
  exact ⟨hpB, hpA, hempty, by omega, by omega⟩

end DigitalSeam

#print axioms DigitalSeam.separate_axes
#print axioms DigitalSeam.decimal_pair_isolation
