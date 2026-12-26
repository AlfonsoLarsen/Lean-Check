module
public import PolySeam.StreamBound
public import PolySeam.EffectiveCalendar

@[expose] public section
namespace PolySeam.Effective
variable {ι : Type} {b : ℕ}

structure Data (S : ι → Stream b) (B : ℕ) : Prop where
  hb : 1 < b
  streams : StreamBound S B
  degree : ∀ i, (S i).d ≤ B
  err : ∀ i (n h : ℕ) (k : ℤ), (h:ℤ) = ((S i).d : ℤ)*n+k →
    |((S i).len h:ℝ) - ((S i).w k * radixScale b n + (S i).m k * (b:ℝ)^n)| ≤
    (B:ℝ) * ((h:ℝ)+1)
  upper : ∀ i (R : ℕ) (k : ℤ), k ≤ (R:ℤ) → |(S i).m k| ≤ phaseMax B R
  small : ∀ i (L : ℕ), 1 ≤ L → ∀ k : ℤ, k < -(phaseRadius B L : ℤ) → (S i).w k ≤ 1 / (L:ℝ)
  large : ∀ i (L : ℕ), 1 ≤ L → ∀ k : ℤ, (phaseRadius B L : ℤ) < k → (L:ℝ) < (S i).w k


/-- The bounded approximation retains all labels in the box and discards
only sufficiently small weights. Full length guarantees exact decoding. -/
structure Geometry (S : ι → Stream b) (D L R A C n : ℕ) : Prop where
  len : ∀ i, (L+10)*(n*b^n) ≤ (S i).len (n^2)
  range : ∀ u : List (ι × ℤ), u.length ≤ D → (∀ x ∈ u, x.2.natAbs ≤ R) →
    ∀ x ∈ realize S n u, 0 < x.2 ∧ x.2 ≤ n^2
  approx : ∀ u : List (ι × ℤ), u.length ≤ D → (∀ x ∈ u, x.2.natAbs ≤ R) →
    |(target S u n:ℝ) - (u.map (weight S)).sum * radixScale b n| ≤
      radixScale b n / (2*(L:ℝ))
  err : ∀ u : List (ι × ℤ), u.length ≤ D → (∀ x ∈ u, x.2.natAbs ≤ R) →
    |(target S u n:ℝ) - (u.map (weight S)).sum * radixScale b n -
      (u.map (correction S)).sum * (b:ℝ)^n| ≤ (A:ℝ)*n
  amp : ∀ u : List (ι × ℤ), u.length ≤ D → (∀ x ∈ u, x.2.natAbs ≤ R) →
    1/(C:ℝ) ≤ |amplitude S (realize S n u)| ∧ |amplitude S (realize S n u)| ≤ (C:ℝ)
  rival : ∀ v : List (ι × ℕ), v.length ≤ D →
    (L+10)*(n*b^n) ≤ cost S v ∨
    ∃ u : List (ι × ℤ), u.length ≤ v.length ∧ (∀ x ∈ u, x.2.natAbs ≤ R) ∧
      (v.length ≤ u.length → v = realize S n u) ∧
      |(cost S v:ℝ) - (u.map (weight S)).sum * radixScale b n| ≤
        2 * radixScale b n / (L:ℝ)

end PolySeam.Effective

