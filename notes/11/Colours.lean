module
public import SignedPair

@[expose] public section

/-!
# Isolation after projection onto the marked coordinates

Rows are powers and columns are marked coordinates, both indexed by S.
A n m lists the finite integer exponents from colour n projected onto
the marked coordinate of m. All remaining slots of n (including switched
off slots and slots in unmarked coordinates) are counted by off n.

The input equalities below are the projected equalities, not a single
real equality of sums of radicals.
-/

namespace PowerSeam

open DigitalSeam

/-- Equality in the signed carry lemma, deduced from Note VII by setting
both lists of square slots and both counts of switched off slots to zero. -/
theorem signed_carry (A : List ℤ) (b : ℕ) (hlen : A.length ≤ b)
    (hw : zweight A = zweight (marks 0 b)) :
    A.Perm (marks 0 b) := by
  have hp := signed_pair_isolation A [] [] 0 0 b 0 0 (by
    apply Prod.Lex.right
    simpa using hlen) (by
    simpa [zweight, marks] using hw)
  exact hp.2.1

/-- For m > 1 a collision of residues a/n = 1/m would require a*m = n. -/
theorem smaller_cannot_project {n m : ℕ} (hn : 0 < n) (hlt : n < m)
    (a : ℕ) : a * m ≠ n := by
  intro he
  cases a with
  | zero => rw [Nat.zero_mul] at he; omega
  | succ a => rw [Nat.succ_mul] at he; omega

/-- Count every slot of a row, including those outside the marked columns. -/
def slotCount (S : Finset ℕ) (off : ℕ → ℕ) (A : ℕ → ℕ → List ℤ) (n : ℕ) : ℕ :=
  off n + ∑ m ∈ S, (A n m).length

/-- The descending lexicographic comparison, restricted to the powers in S. -/
def DescLex (S : Finset ℕ) (e t : ℕ → ℕ) : Prop :=
  ∀ m ∈ S, (∀ n ∈ S, m < n → e n = t n) → e m ≤ t m

/-- All the slots in this row are spent on its own marked coordinate. -/
def MarkedRow (S : Finset ℕ) (t off : ℕ → ℕ) (A : ℕ → ℕ → List ℤ) (n : ℕ) : Prop :=
  slotCount S off A n = t n ∧ (A n n).Perm (marks 0 (t n)) ∧
    off n = 0 ∧ ∀ m ∈ S, m ≠ n → A n m = []

private theorem descend (S : Finset ℕ) (P : ℕ → Prop)
    (step : ∀ m ∈ S, (∀ n ∈ S, m < n → P n) → P m) :
    ∀ m ∈ S, P m := by
  classical
  intro m hm
  by_contra hp
  let bad := S.filter (fun n => ¬ P n)
  have hbad : bad.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, hp⟩⟩
  let k := bad.max' hbad
  have hk : k ∈ bad := Finset.max'_mem bad hbad
  obtain ⟨hks, hkp⟩ := Finset.mem_filter.mp hk
  apply hkp
  apply step k hks
  intro n hn hkn
  by_contra hpn
  have hnb : n ∈ bad := Finset.mem_filter.mpr ⟨hn, hpn⟩
  have hle : n ≤ k := Finset.le_max' bad n hnb
  exact (not_le.mpr hkn) hle

private theorem spend_row (S : Finset ℕ) (t off : ℕ → ℕ)
    (A : ℕ → ℕ → List ℤ) (m : ℕ) (hm : m ∈ S)
    (hcount : slotCount S off A m ≤ t m)
    (hw : zweight (A m m) = zweight (marks 0 (t m))) :
    MarkedRow S t off A m := by
  have hsplit : slotCount S off A m =
      off m + ((∑ j ∈ S.erase m, (A m j).length) + (A m m).length) := by
    unfold slotCount
    rw [Finset.sum_erase_add S (fun j => (A m j).length) hm]
  have hlen : (A m m).length ≤ t m := by omega
  have hp := signed_carry (A m m) (t m) hlen hw
  have heq := hp.length_eq
  simp only [marks, List.length_map, List.length_range] at heq
  refine ⟨by omega, hp, by omega, ?_⟩
  intro j hj hne
  have hmem : j ∈ S.erase m := Finset.mem_erase.mpr ⟨hne, hj⟩
  have hle := Finset.single_le_sum (f := fun k => (A m k).length)
    (fun _ _ => Nat.zero_le _) hmem
  have hz : (A m j).length = 0 := by omega
  simpa using hz

/-- Proposition 8 after coordinate projection. Smaller powers are excluded
by triangularity; the descending hypothesis excludes all larger powers. -/
theorem colour_isolation (S : Finset ℕ) (t off : ℕ → ℕ) (A : ℕ → ℕ → List ℤ)
    (hpos : ∀ n ∈ S, 0 < n)
    (htri : ∀ n ∈ S, ∀ m ∈ S, n < m → A n m = [])
    (hlex : DescLex S (slotCount S off A) t)
    (hcoord : ∀ m ∈ S, (∑ n ∈ S, (n : ℝ) * zweight (A n m)) =
      (m : ℝ) * zweight (marks 0 (t m))) :
    ∀ m ∈ S, MarkedRow S t off A m := by
  apply descend S (MarkedRow S t off A)
  intro m hm ih
  have hcount := hlex m hm (fun n hn hlt => (ih n hn hlt).1)
  have hsum : (∑ n ∈ S, (n : ℝ) * zweight (A n m)) =
      (m : ℝ) * zweight (A m m) := by
    apply Finset.sum_eq_single m
    · intro n hn hne
      have hempty : A n m = [] := by
        rcases lt_or_gt_of_ne hne with h | h
        · exact htri n hn m hm h
        · exact (ih n hn h).2.2.2 m hm (Ne.symm hne)
      simp [hempty, zweight]
    · exact fun h => (h hm).elim
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hpos m hm
  exact spend_row S t off A m hm hcount
    (mul_left_cancel₀ hmp.ne' (hsum.symm.trans (hcoord m hm)))

/-- Residue version. Column 1 is rational; a slot from n in any other
marked column m must come from a residue satisfying a/n = 1/m. -/
theorem colour_isolation_of_residues (S : Finset ℕ) (t off : ℕ → ℕ)
    (A : ℕ → ℕ → List ℤ) (hpos : ∀ n ∈ S, 0 < n)
    (hsupport : ∀ n ∈ S, ∀ m ∈ S, A n m ≠ [] → m = 1 ∨ ∃ a : ℕ, a * m = n)
    (hlex : DescLex S (slotCount S off A) t)
    (hcoord : ∀ m ∈ S, (∑ n ∈ S, (n : ℝ) * zweight (A n m)) =
      (m : ℝ) * zweight (marks 0 (t m))) :
    ∀ m ∈ S, MarkedRow S t off A m := by
  refine colour_isolation S t off A hpos ?_ hlex hcoord
  intro n hn m hm hlt
  by_contra hne
  have hnpos := hpos n hn
  rcases hsupport n hn m hm hne with he | ⟨a, ha⟩
  · omega
  · exact smaller_cannot_project hnpos hlt a ha

end PowerSeam

#print axioms PowerSeam.signed_carry
#print axioms PowerSeam.colour_isolation_of_residues
