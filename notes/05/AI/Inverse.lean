module

public import AI.Span

/-!
# Pulling back a space of truncated rows

For z' = z + (z₀ + z₁) x eᵢ the replacement of one old coordinate by a
new one costs one further power of x in the error. The outer induction
stops at the target precision. No division by 1+x is required.
-/

@[expose] public section
open Kepler.Moving
namespace SeamAI
noncomputable section

variable {K : Type} [Field K] {B : Subfield K} {S : Subring K} {X x c : K}
  {N m d : ℕ} {κ : Type} {g : κ → K} {z z' : Fin 2 → K}

private lemma jetSpan_back_one (i j : Fin 2)
    (hstep : ∀ j, z' j = z j + if j = i then (z 0 + z 1)*x else 0)
    {t : ℕ} {w : K} (hz' : JetSpan B S X N g (x^t * (z' j * w)))
    (hz0 : JetSpan B S X N g (x^(t+1) * (z 0 * w)))
    (hz1 : JetSpan B S X N g (x^(t+1) * (z 1 * w))) :
    JetSpan B S X N g (x^t * (z j * w)) := by
  rw [hstep j] at hz'
  by_cases he : j = i
  · rw [ite_eq_left he] at hz'
    convert hz'.sub (hz0.add hz1) using 1
    ring
  · simpa only [ite_eq_right he, add_zero] using hz'

private lemma jetSpan_back_mixed (hBS : B.toSubring ≤ S) (hX : X ∈ S)
    (hg : ∀ a, g a ∈ S) (hz : ∀ j, z j ∈ S) (hz' : ∀ j, z' j ∈ S)
    (i : Fin 2) (hstep : ∀ j, z' j = z j + if j=i then (z 0 + z 1)*x else 0)
    (hm : 0 < m) (hc : c ∈ B) (hx : x = X^m*c)
    (h : ∀ p q : ℕ, p+q ≤ d → JetSpan B S X N g ((z' 0)^p * (z' 1)^q)) :
    ∀ s t : ℕ, N ≤ s+t → ∀ a b p q : ℕ, a+b+p+q ≤ d →
      JetSpan B S X N g (x^t * (z 0^a * z 1^b * z' 0^p * z' 1^q)) := by
  intro s
  induction s with
  | zero =>
    intro t ht a b p q _
    apply JetSpan.of_scaled
    rw [zero_add] at ht
    apply Scaled.weaken (i := m*t) _ hX (ht.trans (Nat.le_mul_of_pos_left _ hm))
    rw [hx, mul_pow, ← pow_mul, mul_assoc]
    exact ⟨_, S.mul_mem (S.pow_mem (hBS hc) _) (S.mul_mem (S.mul_mem
      (S.mul_mem (S.pow_mem (hz 0) _) (S.pow_mem (hz 1) _))
      (S.pow_mem (hz' 0) _)) (S.pow_mem (hz' 1) _)), rfl⟩
  | succ s ih =>
    intro t ht a
    have higher := ih (t+1) (by omega)
    induction a with
    | zero =>
      intro b
      induction b with
      | zero =>
        intro p q hdeg
        have h0 := (h p q (by omega)).shift hBS hX hg (m*t)
        have h1 := h0.coe_mul hBS (B.pow_mem hc t)
        rw [hx, mul_pow, ← pow_mul]
        convert h1 using 1
        ring
      | succ b hb =>
        intro p q hdeg
        have h0 := hb p (q+1) (by omega)
        have h1 := higher 1 b p q (by omega)
        have h2 := higher 0 (b+1) p q (by omega)
        have h3 := jetSpan_back_one (B := B) (S := S) (X := X) (N := N) (g := g)
          i 1 hstep (t := t) (w := z 1 ^ b * z' 0^p * z' 1^q)
          (by convert h0 using 1; ring)
          (by convert h1 using 1; ring)
          (by convert h2 using 1; ring)
        convert h3 using 1
        ring
    | succ a ha =>
      intro b p q hdeg
      have h0 := ha b (p+1) q (by omega)
      have h1 := higher (a+1) b p q (by omega)
      have h2 := higher a (b+1) p q (by omega)
      have h3 := jetSpan_back_one (B := B) (S := S) (X := X) (N := N) (g := g)
        i 0 hstep (t := t) (w := z 0 ^ a * z 1 ^ b * z' 0^p * z' 1^q)
        (by convert h0 using 1; ring)
        (by convert h1 using 1; ring)
        (by convert h2 using 1; ring)
      convert h3 using 1
      ring

/-- The same family of generators suffices for all monomials in the preceding
state, at the same precision and without increasing the total degree. -/
theorem jetSpan_inverse (hBS : B.toSubring ≤ S) (hX : X ∈ S)
    (hg : ∀ a, g a ∈ S) (hz : ∀ j, z j ∈ S) (hz' : ∀ j, z' j ∈ S)
    (i : Fin 2) (hstep : ∀ j, z' j = z j + if j=i then (z 0 + z 1)*x else 0)
    (hm : 0 < m) (hc : c ∈ B) (hx : x = X^m*c)
    (h : ∀ p q : ℕ, p+q ≤ d → JetSpan B S X N g ((z' 0)^p * (z' 1)^q)) :
    ∀ p q : ℕ, p+q ≤ d → JetSpan B S X N g ((z 0)^p * (z 1)^q) := by
  intro p q hpq
  simpa only [pow_zero, one_mul, mul_one] using
    jetSpan_back_mixed hBS hX hg hz hz' i hstep hm hc hx h N 0 (by omega) p q 0 0 hpq

end
end SeamAI
