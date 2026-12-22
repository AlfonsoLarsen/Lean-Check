module
public import Radical
public import Colours

@[expose] public section

/-! # Uniqueness of the marked word (Proposition 8)

A n i lists the integer shifts of the active slots of power n in radical
coordinate i. The total e n also counts slots sent to minus infinity.
The support equation i*n = a*D is exactly the residue constraint. D may
be any positive common multiple of the exponents, including their lcm.
-/

open Finset DigitalSeam
noncomputable section
namespace PowerSeam

variable {D : ℕ}

def coord (hD : 0 < D) (m : ℕ) : Fin D :=
  if hm : 1 < m then ⟨D/m, Nat.div_lt_self hD hm⟩ else ⟨0,hD⟩

private theorem coord_product (hD : 0 < D) {m : ℕ} (hm : 1 < m) (hd : m ∣ D) :
    (coord hD m).val * m = D := by
  simp only [coord, dite_eq_left hm]
  exact Nat.div_mul_cancel hd

private theorem coord_pos (hD : 0 < D) {m : ℕ} (hm : 1 < m) (hd : m ∣ D) :
    0 < (coord hD m).val := by
  have h := coord_product hD hm hd
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn, zero_mul] at h
  omega

theorem coord_inj (hD : 0 < D) (S : Finset ℕ)
    (hs : ∀ m ∈ S, 0 < m ∧ m ∣ D) : Set.InjOn (coord hD) ↑S := by
  intro m hm n hn he
  obtain ⟨mp,md⟩ := hs m hm
  obtain ⟨np,nd⟩ := hs n hn
  by_cases h : 1 < m
  · have hmp := coord_pos hD h md
    by_cases k : 1 < n
    · have ha := coord_product hD k nd
      rw [← he] at ha
      exact Nat.eq_of_mul_eq_mul_left hmp ((coord_product hD h md).trans ha.symm)
    · rw [he] at hmp
      simp [coord, k] at hmp
  · by_cases k : 1 < n
    · have hnp := coord_pos hD k nd
      rw [← he] at hnp
      simp [coord, h] at hnp
    · omega

def qweight (l : List ℤ) : ℚ := (l.map (fun j => (10:ℚ)^j)).sum

theorem qweight_real (l : List ℤ) : (qweight l : ℝ) = zweight l := by
  induction l with
  | nil => simp [qweight, zweight]
  | cons j l ih =>
    have h10 : ((10:ℚ):ℝ) = 10 := by norm_num
    simp only [qweight, zweight, List.map_cons, List.sum_cons, Rat.cast_add,
      Rat.cast_zpow, h10] at ih ⊢
    rw [ih]

def wordCoord (S : Finset ℕ) (A : ℕ → Fin D → List ℤ) (i : Fin D) : ℚ :=
  ∑ n ∈ S, (n : ℚ) * qweight (A n i)

def targetCoord (hD : 0 < D) (S : Finset ℕ) (t : ℕ → ℕ) (i : Fin D) : ℚ :=
  ∑ m ∈ S, if coord hD m = i then (m : ℚ) * qweight (marks 0 (t m)) else 0

/-- One real equality of the two radical sums forces the full set of marked slots. -/
theorem isolation {x : ℝ} (hD : 0 < D) (hx : x^D = 10)
    (S : Finset ℕ) (e t : ℕ → ℕ) (A : ℕ → Fin D → List ℤ)
    (hs : ∀ n ∈ S, 0 < n ∧ n ∣ D)
    (hsupp : ∀ n ∈ S, ∀ i, A n i ≠ [] → ∃ a : ℕ, i.val*n = a*D)
    (hc : ∀ n ∈ S, (∑ i : Fin D, (A n i).length) ≤ e n)
    (hl : DescLex S e t)
    (hw : (∑ i : Fin D, (wordCoord S A i : ℝ) * x^i.val) =
      ∑ i : Fin D, (targetCoord hD S t i : ℝ) * x^i.val) :
    ∀ n ∈ S, e n = t n ∧ (A n (coord hD n)).Perm (marks 0 (t n)) ∧
      (∑ i : Fin D, (A n i).length) = e n ∧ ∀ i, i ≠ coord hD n → A n i = [] := by
  have hi := coord_inj hD S hs
  let B := fun n m => A n (coord hD m)
  let off := fun n => e n - ∑ m ∈ S, (B n m).length
  have hcnt : ∀ n ∈ S, slotCount S off B n = e n := by
    intro n hn
    have hle : (∑ m ∈ S, (B n m).length) ≤ e n := by
      calc
        _ = ∑ i ∈ S.image (coord hD), (A n i).length := (sum_image (f := fun i => (A n i).length) hi).symm
        _ ≤ ∑ i : Fin D, (A n i).length :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
        _ ≤ e n := hc n hn
    exact Nat.sub_add_cancel hle
  have hproj := radical_projection hD hx _ _ hw
  have marked : ∀ n ∈ S, MarkedRow S t off B n := by
    apply colour_isolation_of_residues S t off B (fun n hn => (hs n hn).1)
    · intro n hn m hm hne
      have hmp := (hs m hm).1
      by_cases h : m = 1
      · exact Or.inl h
      have hm1 : 1 < m := by omega
      obtain ⟨a,ha⟩ := hsupp n hn (coord hD m) hne
      refine Or.inr ⟨a, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (coord_pos hD hm1 (hs m hm).2)
      rw [ha, mul_left_comm, coord_product hD hm1 (hs m hm).2]
    · intro m hm ih
      rw [hcnt m hm]
      exact hl m hm (fun n hn hmn => (hcnt n hn).symm.trans (ih n hn hmn))
    · intro m hm
      have ht : targetCoord hD S t (coord hD m) = (m:ℚ)*qweight (marks 0 (t m)) := by
        unfold targetCoord
        rw [sum_eq_single_of_mem m hm]
        · simp
        · intro n hn hne
          exact ite_eq_right (fun he => hne (hi hn hm he))
      have eq := congrArg (fun q : ℚ => (q:ℝ)) ((hproj (coord hD m)).trans ht)
      simpa only [wordCoord, B, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast,
        qweight_real] using eq
  intro n hn
  have hen := (hcnt n hn).symm.trans (marked n hn).1
  have hp : (A n (coord hD n)).Perm (marks 0 (t n)) := (marked n hn).2.1
  have hlen := hp.length_eq
  simp only [marks, List.length_map, List.length_range] at hlen
  have hsplit := sum_erase_add (univ : Finset (Fin D)) (fun i => (A n i).length)
    (mem_univ (coord hD n))
  have hle := hc n hn
  refine ⟨hen, hp, by omega, ?_⟩
  intro i hne
  have hi' := single_le_sum (f := fun j => (A n j).length) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hne,mem_univ i⟩)
  have hz : (A n i).length = 0 := by omega
  simpa using hz

end PowerSeam
end

#print axioms PowerSeam.coord_inj
#print axioms PowerSeam.isolation
