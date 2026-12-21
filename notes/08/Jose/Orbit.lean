module
public import Mathlib

@[expose] public section

/-!
# Josephus positions and reset times

Seats are numbered from zero. The value at size zero is a harmless convention
which lets every generating function below be indexed from zero.
-/

namespace Jose

open Filter Topology

/-- The zero-based position of the survivor. -/
def J (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (J p n + p) % (n+1)

@[simp] theorem J_zero (p : ℕ) : J p 0 = 0 := rfl

@[simp] theorem J_one (p : ℕ) : J p 1 = 0 := by simp [J, Nat.mod_one]

theorem J_succ (p n : ℕ) : J p (n+1) = (J p n + p) % (n+1) := rfl

theorem J_lt (p : ℕ) {n : ℕ} (hn : 0 < n) : J p n < n := by
  cases n with
  | zero => omega
  | succ n => exact Nat.mod_lt _ hn

theorem J_le (p n : ℕ) : J p n ≤ n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact (J_lt p (Nat.succ_pos n)).le

/-- Starting with circle size p, a reset occurs exactly when the raw increment
crosses the modulus. -/
def Jump (p n : ℕ) : Prop := p ≤ n ∧ n ≤ J p (n-1) + p

private theorem jump_step {p n : ℕ} (hp : 2 ≤ p) (h : Jump p n) :
    J p n + n = J p (n-1) + p := by
  obtain ⟨hn, h⟩ := h
  have hj := J_lt p (n := n-1) (by omega)
  have he : J p n = (J p (n-1) + p) % n := by
    cases n with
    | zero => omega
    | succ n => rfl
  rw [he, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  omega

theorem jump_bound {p n : ℕ} (hp : 2 ≤ p) (h : Jump p n) : J p n ≤ p - 2 := by
  have he := jump_step hp h
  have hn := h.1
  have hj := J_lt p (n := n-1) (by omega)
  omega

private theorem no_jump_step {p n : ℕ} (hp : 2 ≤ p) (hn : p ≤ n)
    (h : ¬ Jump p n) : J p n = J p (n-1) + p := by
  have hl : J p (n-1) + p < n := lt_of_not_ge fun e => h ⟨hn,e⟩
  cases n with
  | zero => omega
  | succ n => exact Nat.mod_eq_of_lt hl

/-- Between successive resets the survivor index grows linearly. -/
private theorem no_jump_run {p x : ℕ} (hp : 2 ≤ p) (hx : p ≤ x) (t : ℕ)
    (h : ∀ n, x < n → n ≤ x+t → ¬ Jump p n) :
    J p (x+t) = J p x + p*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, no_jump_step hp (n := x+t+1) (by omega)
      (h _ (by omega) (by omega)), Nat.add_sub_cancel, ih (fun n a b => h n a (by omega))]
    rw [Nat.mul_succ, Nat.add_assoc]

theorem next_exists {p : ℕ} (hp : 2 ≤ p) (a : ℕ) :
    ∃ n, a < n ∧ Jump p n := by
  by_contra! h
  let x := a+p
  have hx : p ≤ x := by unfold x; omega
  have ha : a ≤ x := by unfold x; omega
  have he := no_jump_run hp hx x (fun n e _ => h n (lt_of_le_of_lt ha e))
  have hj := J_lt p (n := x+x) (by omega)
  have hm := Nat.mul_le_mul_right x hp
  omega

/-- Increasing enumeration of the reset positions from size p onwards.
The values for p below two are outside the application. -/
noncomputable def u (p : ℕ) : ℕ → ℕ := by
  classical
  exact Nat.rec p (fun _ x => if hp : 2 ≤ p then Nat.find (next_exists hp x) else x+1)

@[simp] theorem u_zero (p : ℕ) : u p 0 = p := rfl

private theorem u_spec {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    u p k < u p (k+1) ∧ Jump p (u p (k+1)) ∧
      ∀ n, u p k < n → Jump p n → u p (k+1) ≤ n := by
  classical
  have e : u p (k+1) = Nat.find (next_exists hp (u p k)) := by
    change (if h : 2 ≤ p then Nat.find (next_exists h (u p k)) else u p k+1) = _
    rw [dite_eq_left hp]
  rw [e]
  have h := Nat.find_spec (next_exists hp (u p k))
  exact ⟨h.1, h.2, fun n h1 h2 => Nat.find_min' _ ⟨h1,h2⟩⟩

theorem u_strictMono {p : ℕ} (hp : 2 ≤ p) : StrictMono (u p) :=
  strictMono_nat_of_lt_succ fun k => (u_spec hp k).1

theorem u_jump {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : Jump p (u p k) := by
  cases k with
  | zero => exact ⟨le_rfl, Nat.le_add_left p _⟩
  | succ k => exact (u_spec hp k).2.1

theorem u_ge {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : p ≤ u p k := (u_jump hp k).1

theorem mem_u_iff {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    n ∈ Set.range (u p) ↔ Jump p n := by
  constructor
  · rintro ⟨k, rfl⟩
    exact u_jump hp k
  · intro hn
    have h : ∃ k, n ≤ u p k := ⟨n, (u_strictMono hp).id_le n⟩
    have he := Nat.find_spec h
    cases e : Nat.find h with
    | zero =>
      rw [e, u_zero] at he
      exact ⟨0, le_antisymm hn.1 he⟩
    | succ k =>
      rw [e] at he
      have hk : u p k < n := lt_of_not_ge (Nat.find_min h (m := k) (by omega))
      exact ⟨k+1, le_antisymm ((u_spec hp k).2.2 n hk hn) he⟩

open scoped Classical in
theorem J_diff {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (hn : p ≤ n) :
    (J p n : ℤ) - (J p (n-1) : ℤ) =
      (p : ℤ) - (if n ∈ Set.range (u p) then (n : ℤ) else 0) := by
  split
  · next h => have := jump_step hp ((mem_u_iff hp n).mp h); omega
  · next h => have := no_jump_step hp hn (mt (mem_u_iff hp n).mpr h); omega


/-- Exact real-valued identity for the error in the reset positions.
In particular, this error is bounded independently of k. -/
theorem u_error {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    ((p : ℝ) - 1) * u p (k+1) - (p : ℝ) * u p k =
      (J p (u p (k+1)) : ℝ) - J p (u p k) := by
  let x := u p k
  let y := u p (k+1)
  obtain ⟨hxy, hy, hmin⟩ := u_spec hp k
  change x < y at hxy
  have hrun := no_jump_run hp (u_ge hp k) (y-1-x) (by
    intro n hn hle hj
    have h : y ≤ n := hmin n hn hj
    change n ≤ x + (y-1-x) at hle
    omega)
  have heq : u p k + (y-1-x) = y-1 := by change x + (y-1-x) = y-1; omega
  rw [heq] at hrun
  have hprod : p * (y-1-x) + p * x + p = p * y := by
    rw [← Nat.mul_add, ← Nat.mul_succ]
    congr 1
    omega
  have hb : J p y + y = J p (y-1) + p := jump_step hp hy
  have ha : J p y + y + p * x = J p x + p * y := by
    change J p (y-1) = J p x + p * (y-1-x) at hrun
    omega
  have hr : (J p y : ℝ) + y + (p : ℝ) * x = J p x + (p : ℝ) * y := by
    exact_mod_cast ha
  change ((p : ℝ) - 1) * y - (p : ℝ) * x = (J p y : ℝ) - J p x
  linarith

private theorem u_Jsmall {p : ℕ} (hp : 2 ≤ p) (a : ℕ → ℕ) :
    Tendsto (fun k => (J p (u p (a k)) : ℝ) / (u p k : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun k => (u p k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (u_strictMono hp).tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ht.const_div_atTop (p : ℝ)) ?_ ?_
  · intro k
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro k
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast le_trans (jump_bound hp (u_jump hp (a k))) (Nat.sub_le p 2)

/-- The limiting ratio is the non-integral rational p/(p-1) for p at least
three, and is 2 in the dyadic case. -/
theorem u_ratio {p : ℕ} (hp : 2 ≤ p) :
    Tendsto (fun k => (u p (k+1) : ℝ) / (u p k : ℝ)) atTop
      (𝓝 ((p : ℝ) / ((p : ℝ) - 1))) := by
  have ht := (u_Jsmall hp (fun k => k+1)).sub (u_Jsmall hp id)
  have h := ((tendsto_const_nhds (x := (p : ℝ))).add ht).div_const ((p : ℝ)-1)
  rw [sub_zero, add_zero] at h
  apply h.congr'
  filter_upwards with k
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hx : 0 < u p k := by have := u_ge hp k; omega
  have hx' : (u p k : ℝ) ≠ 0 := by positivity
  dsimp
  field_simp
  linarith [u_error hp k]

end Jose
