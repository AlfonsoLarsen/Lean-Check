module
public import Setup

@[expose] public section

/-!
# Collection of the slots of one power

The free ultrafilter first selects a fixed residue modulo the power.
Each nonvanishing slot then has a fixed integral shift and a radical
coordinate. If all slots are accounted for in the marked coordinate,
the limiting list recovers the exact positions on a set in the filter.
-/

open Seam Seam.Window DigitalSeam Filter Topology Finset
noncomputable section
namespace PowerSeam

variable {D : ℕ}

private def markedWidth (n N : ℕ) (j : ℤ) : ℕ :=
  n * shift N j + (if n = 1 then 0 else 1)

private def readRow (n N : ℕ) (A : List ℤ) : ℕ :=
  (A.map (fun j => len (n-1) (markedWidth n N j))).sum

private theorem classifySlot (hD : 0 < D) {x : ℝ} (hx : x^D = 10) (xp : 0 < x)
    (n : ℕ) (hn : 0 < n) (hd : n ∣ D) (N h : ℕ → ℕ) (hN : Tendsto N U atTop)
    (K : ℝ) (hbd : ∀ᶠ k in U, (len (n-1) (h k) : ℝ) / scale (N k) ≤ K) :
    Tendsto (fun k => (len (n-1) (h k) : ℝ) / scale (N k)) U (𝓝 0) ∨
    ∃ (i : Fin D) (j : ℤ), (∃ a : ℕ, i.val * n = a * D) ∧
      Tendsto (fun k => (len (n-1) (h k) : ℝ) / scale (N k)) U
        (𝓝 ((n:ℝ) * x^i.val * (10:ℝ)^j)) ∧
      (i = coord hD n → ∀ᶠ k in U, h k = markedWidth n (N k) j ∧ 0 < h k) := by
  let q := fun k => h k / n
  have hres : ∀ᶠ k in U, ∃ a ∈ Set.Icc 0 (n-1), h k = n * q k + a := by
    apply Eventually.of_forall
    intro k
    have ht := Nat.mod_lt (h k) hn
    exact ⟨h k % n, ⟨Nat.zero_le _, by omega⟩, (Nat.div_add_mod (h k) n).symm⟩
  obtain ⟨a, ha, he⟩ := (Ultrafilter.eventually_exists_mem_iff
    (Set.finite_Icc 0 (n-1))).mp hres
  have ha' : a < n := by have := ha.2; omega
  have hdv := Nat.div_mul_cancel hd
  have hdpos : 0 < D/n := by
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle, zero_mul] at hdv
    omega
  have hib : a * (D/n) < D := by
    calc
      _ < n * (D/n) := Nat.mul_lt_mul_of_pos_right ha' hdpos
      _ = D := (Nat.mul_comm _ _).trans hdv
  let i : Fin D := ⟨a * (D/n), hib⟩
  have hi : i.val * n = a * D := by
    change a * (D/n) * n = a * D
    rw [Nat.mul_assoc, hdv]
  have hone : n-1+1 = n := by omega
  have hr : (x^i.val)^(n-1+1) = (10:ℝ)^a := by
    rw [← pow_mul, hone, hi, Nat.mul_comm a D, pow_mul, hx]
  have hb : ∀ᶠ k in U, (len (n-1) ((n-1+1)*q k+a) : ℝ) / scale (N k) ≤ K := by
    filter_upwards [he, hbd] with k hk hbk
    rwa [hone, ← hk]
  have hc : (fun k => (len (n-1) ((n-1+1)*q k+a) : ℝ) / scale (N k)) =ᶠ[U]
      (fun k => (len (n-1) (h k) : ℝ) / scale (N k)) := by
    filter_upwards [he] with k hk
    simp only [hone, hk]
  rcases residue_slot (n-1) a (x^i.val) (by positivity) hr N q hN K hb with
    hz | ⟨j, hj, hj'⟩
  · exact Or.inl (hz.congr' hc)
  right
  refine ⟨i, j, ⟨a, hi⟩, ?_, ?_⟩
  · have hcast : ((n-1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hone
    rw [hcast] at hj
    exact hj.congr' hc
  intro hic
  have han : a = if n = 1 then 0 else 1 := by
    by_cases hn1 : n = 1
    · rw [ite_eq_left hn1]
      omega
    rw [ite_eq_right hn1]
    have hg : 1 < n := by omega
    have hap : a * D = D := by
      rw [← hi, hic]
      simp only [coord, dite_eq_left hg]
      exact hdv
    apply Nat.eq_of_mul_eq_mul_left hD
    rw [Nat.mul_comm D a, hap, Nat.mul_one]
  filter_upwards [he, hj', hN.eventually (eventually_gt_atTop (-j).toNat)] with k hk hq hlarge
  have hs : 0 < shift (N k) j := by unfold shift; omega
  rw [hk, hq, han]
  exact ⟨rfl, by positivity⟩

private def addSlot (A : Fin D → List ℤ) (i : Fin D) (j : ℤ) (r : Fin D) : List ℤ :=
  if r = i then j :: A r else A r

private theorem length_addSlot (A : Fin D → List ℤ) (i : Fin D) (j : ℤ) :
    (∑ r : Fin D, (addSlot A i j r).length) = 1 + ∑ r : Fin D, (A r).length := by
  calc
    _ = ∑ r : Fin D, ((if r = i then 1 else 0) + (A r).length) := by
      apply sum_congr rfl
      intro r _
      by_cases h : r = i <;> simp [addSlot, h, Nat.add_comm]
    _ = _ := by rw [sum_add_distrib]; simp

private theorem value_addSlot (A : Fin D → List ℤ) (i : Fin D) (j : ℤ) (n : ℕ) (x : ℝ) :
    (∑ r : Fin D, ((n:ℝ) * zweight (addSlot A i j r)) * x^r.val) =
      (n:ℝ) * x^i.val * (10:ℝ)^j + ∑ r : Fin D, ((n:ℝ) * zweight (A r)) * x^r.val := by
  calc
    _ = ∑ r : Fin D, ((if r = i then (n:ℝ) * x^i.val * (10:ℝ)^j else 0) +
        ((n:ℝ) * zweight (A r)) * x^r.val) := by
      apply sum_congr rfl
      intro r _
      by_cases h : r = i
      · subst r
        simp [addSlot, zweight]
        ring
      · simp [addSlot, h]
    _ = _ := by rw [sum_add_distrib]; simp

private theorem row_cons {d : ℕ} (m : ℕ) (h : Fin (d+1) → ℕ → ℕ) (k : ℕ) :
    total m h k = len m (h 0 k) + total m (fun i : Fin d => h i.succ) k := by
  unfold total
  rw [Fin.sum_univ_succ]

private theorem row_limit {d : ℕ} (m : ℕ) (h : Fin (d+1) → ℕ → ℕ)
    (N : ℕ → ℕ) {x y : ℝ}
    (h0 : Tendsto (fun k => (len m (h 0 k) : ℝ) / scale (N k)) U (𝓝 x))
    (h1 : Tendsto (fun k => (total m (fun i : Fin d => h i.succ) k : ℝ) /
      scale (N k)) U (𝓝 y)) :
    Tendsto (fun k => (total m h k : ℝ) / scale (N k)) U (𝓝 (x+y)) := by
  apply (h0.add h1).congr'
  exact Eventually.of_forall fun k => by simp only [row_cons, Nat.cast_add, add_div]

private theorem gatherRow (hD : 0 < D) {x : ℝ} (hx : x^D=10) (xp : 0<x)
    (n : ℕ) (hn : 0<n) (hd : n ∣ D) (N : ℕ → ℕ) (hN : Tendsto N U atTop)
    (K : ℝ) (d : ℕ) (h : Fin d → ℕ → ℕ)
    (hbd : ∀ i, ∀ᶠ k in U, (len (n-1) (h i k) : ℝ) / scale (N k) ≤ K) :
    ∃ A : Fin D → List ℤ,
      (∀ i, A i ≠ [] → ∃ a : ℕ, i.val*n = a*D) ∧
      (∑ i : Fin D, (A i).length) ≤ d ∧
      Tendsto (fun k => (total (n-1) h k : ℝ) / scale (N k)) U
        (𝓝 (∑ i : Fin D, ((n:ℝ) * zweight (A i)) * x^i.val)) ∧
      ((A (coord hD n)).length = d → ∀ᶠ k in U,
        total (n-1) h k = readRow n (N k) (A (coord hD n)) ∧ ∀ i, 0 < h i k) := by
  induction d with
  | zero =>
    refine ⟨fun _ => [], by simp, by simp, ?_, ?_⟩
    · simp [total, zweight]
    · simp [total, readRow]
  | succ d ih =>
    obtain ⟨A, hs, hc, ht, he⟩ := ih (fun i => h i.succ) (fun i => hbd i.succ)
    have hlen : (A (coord hD n)).length ≤ d :=
      (single_le_sum (f := fun i => (A i).length) (fun _ _ => Nat.zero_le _)
        (mem_univ (coord hD n))).trans hc
    rcases classifySlot hD hx xp n hn hd N (h 0) hN K (hbd 0) with
      hz | ⟨i, j, hsupp, hj, hj'⟩
    · refine ⟨A, hs, by omega, ?_, ?_⟩
      · simpa only [zero_add] using row_limit (n-1) h N hz ht
      · intro hh
        omega
    refine ⟨addSlot A i j, ?_, ?_, ?_, ?_⟩
    · intro r hr
      by_cases hr' : r = i
      · subst r
        exact hsupp
      · exact hs r (by simpa [addSlot, hr'] using hr)
    · rw [length_addSlot]
      omega
    · rw [value_addSlot]
      exact row_limit (n-1) h N hj ht
    · intro hh
      have hi : coord hD n = i := by
        by_contra hne
        simp [addSlot, hne] at hh
        omega
      subst i
      have hh' : (A (coord hD n)).length = d := by simpa [addSlot] using hh
      filter_upwards [he hh', hj' rfl] with k hk hk'
      constructor
      · rw [row_cons, hk'.1, hk.1]
        simp [addSlot, readRow]
      · intro r
        exact Fin.cases hk'.2 (fun s => hk.2 s) r

private theorem range_as_fn (v : ℕ) :
    List.range v = List.ofFn (fun i : Fin v => i.val) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [List.range_succ_eq_map, List.ofFn_succ, ih, List.map_ofFn]
    rfl

private theorem read_marked (n N b : ℕ) :
    readRow n N (marks 0 b) = rowTarget n N b := by
  simp only [readRow, marks, range_as_fn, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, markedWidth, shift, zero_add, rowTarget, mark]
  apply Finset.sum_congr rfl
  intro i _
  rw [show ((N : ℤ) + (i.val : ℤ)).toNat = N + i.val by omega]

/-- All bounded slots of one power, grouped by radical coordinate.
If the marked column uses all slots with the prescribed shifts, the exact
word realizes the row target and every selected boundary is positive. -/
theorem collect (hD : 0<D) {x : ℝ} (hx : x^D=10) (xp : 0<x)
    (n : ℕ) (hn : 0<n) (hd : n ∣ D)
    (N : ℕ → ℕ) (hN : Tendsto N U atTop) (d : ℕ) (h : Fin d → ℕ → ℕ)
    (K : ℝ) (hbd : ∀ i, ∀ᶠ k in U, (Seam.len (n-1) (h i k):ℝ) / Seam.scale (N k) ≤ K) :
    ∃ A : Fin D → List ℤ,
      (∀ i, A i ≠ [] → ∃ a : ℕ, i.val*n=a*D) ∧
      (∑ i : Fin D, (A i).length) ≤ d ∧
      Tendsto (fun k => ((∑ i : Fin d, Seam.len (n-1) (h i k) : ℕ):ℝ) / Seam.scale (N k)) U
        (𝓝 (∑ i : Fin D, ((n:ℝ) * zweight (A i)) * x^i.val)) ∧
      (∀ b : ℕ, d=b → (A (coord hD n)).Perm (marks 0 b) → ∀ᶠ k in U,
        (∑ i : Fin d, Seam.len (n-1) (h i k)) = rowTarget n (N k) b ∧ ∀ i, 0<h i k) := by
  obtain ⟨A, hs, hc, ht, he⟩ := gatherRow hD hx xp n hn hd N hN K d h hbd
  refine ⟨A, hs, hc, ht, ?_⟩
  intro b hdb hp
  have hlen := hp.length_eq
  simp only [marks, List.length_map, List.length_range] at hlen
  filter_upwards [he (hlen.trans hdb.symm)] with k hk
  have hread : readRow n (N k) (A (coord hD n)) = readRow n (N k) (marks 0 b) :=
    (hp.map (fun j => len (n-1) (markedWidth n (N k) j))).sum_eq
  exact ⟨hk.1.trans (hread.trans (read_marked n (N k) b)), hk.2⟩

end PowerSeam
end

#print axioms PowerSeam.collect
