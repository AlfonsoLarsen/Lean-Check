module
public import PolySeam.StreamBound

@[expose] public section
/-! # Effective estimates at a single scale

The proof separates the integer budget estimates from the bounds on real
sums. The threshold works simultaneously for every supported coefficient
vector at every scale above it, including empty words.
-/
namespace PolySeam
open Finset

variable {ι : Type} {b B D L n r g : ℕ}

private theorem quartic_le_radix (hb : 1 < b) (hn : 16 ≤ n) : n^4 ≤ b^n := by
  refine le_trans ?_ (Nat.pow_le_pow_left (show 2 ≤ b from hb) n)
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h : 16 * (n+1) ≤ 17*n := by omega
    have hp := Nat.pow_le_pow_left h 4
    rw [mul_pow, mul_pow] at hp
    rw [pow_succ 2 n]
    omega

/-- All powers needed for one invocation of the gap argument. -/
theorem force_budget (hb : 1 < b) (hL : 1 ≤ L)
    (hn : forceThreshold B D L r ≤ n) :
    let g := (n*b^n)/L
    1 ≤ g ∧ B * (n^2 + 1)^2 * r * D ≤ g ∧
    B * (n^2 + 1)^D * B^D ≤ b^g ∧ B * (4*B)^D ≤ b^g := by
  let g := (n*b^n)/L
  let C := 1 + B + 2*D + 4*B*D + 4*B*r*D
  obtain ⟨hn16, hnC⟩ := max_le_iff.mp hn
  have hn' : 0 < n := by omega
  have hbg : C*n^4 ≤ g := by
    apply (Nat.le_div_iff_mul_le hL).mpr
    rw [show C*n^4*L = L*C*n^4 by ring]
    exact Nat.mul_le_mul hnC (quartic_le_radix hb hn16)
  have hC : C ≤ g := (Nat.le_mul_of_pos_right _ (pow_pos hn' 4)).trans hbg
  have hp (k : ℕ) : k ≤ b^k :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (show 2 ≤ b from hb) k)
  have hsq : n^2 + 1 ≤ 2*n^2 := by
    have := Nat.one_le_pow 2 n hn'
    omega
  have h4 : n^2 + 1 ≤ 2*n^4 :=
    hsq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn' (by decide)))
  refine ⟨by unfold C at hC; omega, ?_, ?_, ?_⟩
  · calc
      _ ≤ B * (2*n^2)^2 * r * D :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left hsq 2)))
      _ = (4*B*r*D)*n^4 := by ring
      _ ≤ C*n^4 := Nat.mul_le_mul_right _ (by unfold C; omega)
      _ ≤ g := hbg
  · have hsize : B + (n^2+1)*D + B*D ≤ g := by
      calc
        _ ≤ B*n^4 + (2*n^4)*D + (B*D)*n^4 :=
          Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ (pow_pos hn' 4))
            (Nat.mul_le_mul_right D h4)) (Nat.le_mul_of_pos_right _ (pow_pos hn' 4))
        _ = (B+2*D+B*D)*n^4 := by ring
        _ ≤ C*n^4 := Nat.mul_le_mul_right _ (by unfold C; rw [show 4*B*D = 4*(B*D) by ring]; omega)
        _ ≤ g := hbg
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul (hp B)
      (Nat.pow_le_pow_left (hp (n^2 + 1)) D)) (Nat.pow_le_pow_left (hp B) D))
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) hsize
  · apply le_trans (Nat.mul_le_mul (hp B) (Nat.pow_le_pow_left (hp (4*B)) D))
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (show B+4*B*D ≤ g by unfold C at hC; omega)

variable {S : ι → Stream b}

/-- Extend a clearing denominator to any multiple. -/
private theorem clears_dvd {x : ℝ} {d e : ℕ} (hd : d ∣ e)
    (hx : ∃ z : ℤ, x * d = (z : ℝ)) : ∃ z : ℤ, x * e = (z : ℝ) := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨z, hz⟩ := hx
  exact ⟨z * k, by rw [Nat.cast_mul, ← mul_assoc, hz, Int.cast_mul, Int.cast_natCast]⟩

private theorem clears_amplitude {d H : ℕ}
    (hclear : ∀ i, ∀ h ≤ H, ∃ z : ℤ, (S i).u h * d = (z : ℝ))
    (v : List (ι × ℕ)) (hv : ∀ x ∈ v, x.2 ≤ H) :
    ∃ z : ℤ, amplitude S v * (↑(d ^ v.length) : ℝ) = (z : ℝ) := by
  induction v with
  | nil => exact ⟨1, by simp [amplitude]⟩
  | cons x v ih =>
    obtain ⟨a, ha⟩ := hclear x.1 x.2 (hv x (List.mem_cons_self ..))
    obtain ⟨z, hz⟩ := ih (fun y hy => hv y (List.mem_cons_of_mem _ hy))
    refine ⟨a * z, ?_⟩
    rw [amp_cons, List.length_cons, pow_succ, Nat.cast_mul, Int.cast_mul, ← ha, ← hz]
    ring

/-- A single denominator simultaneously clears all expansion coefficients. -/
theorem StreamBound.clear [Fintype ι] [DecidableEq ι] (hS : StreamBound S B) (hb : 1 < b)
    (hbudget : B * (n^2 + 1)^2 * Fintype.card ι * D ≤ g)
    (s : Finset (List ι)) (hq : ∀ t ∈ s, t.length ≤ D) (p : List ι → ℤ) :
    ∃ d : ℕ, 0 < d ∧ d ≤ b^g ∧ ∀ v ∈ terms (n^2) s,
      ∃ z : ℤ, coeff S p v * d = (z : ℝ) := by
  choose d hpos hbound hclear using fun i => hS.den i (n^2)
  let a := ∏ i, d i
  have ha : 0 < a := prod_pos (fun i _ => hpos i)
  have ha' : a ≤ (b^(B*(n^2 + 1)^2))^(Fintype.card ι) := by
    have := prod_le_prod (s := (univ : Finset ι)) (fun i _ => hbound i)
    simpa only [prod_const,card_univ] using this
  refine ⟨a ^ D, pow_pos ha D, ?_, ?_⟩
  · apply (Nat.pow_le_pow_left ha' D).trans
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by rw [← Nat.mul_assoc]; exact hbudget)
  · intro v hv
    obtain ⟨hmem, hv'⟩ := mem_terms.mp hv
    have hl : v.length ≤ D := by simpa only [List.length_map] using hq _ hmem
    have hc (i) (h) (hh : h ≤ n^2) : ∃ z : ℤ, (S i).u h * a = (z : ℝ) :=
      clears_dvd (dvd_prod_of_mem d (mem_univ i)) (hclear i h hh)
    obtain ⟨z,hz⟩ := clears_dvd (Nat.pow_dvd_pow a hl) (clears_amplitude hc v hv')
    exact ⟨p (v.map Prod.fst) * z, by rw [coeff, mul_assoc, hz, Int.cast_mul]⟩

/-- A product bound independent of the chosen widths. -/
theorem StreamBound.amplitude_le (hS : StreamBound S B) (v : List (ι × ℕ)) :
    |amplitude S v| ≤ (B:ℝ)^v.length := by
  induction v with
  | nil => simp [amplitude]
  | cons x v ih =>
    rw [amp_cons, abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul (hS.amp _ _) ih (abs_nonneg _) (Nat.cast_nonneg _)

/-- Bound the sum before any factors of the form `b^(-cost)`. -/
theorem StreamBound.size [DecidableEq ι] (hS : StreamBound S B)
    (hbudget : B * (n^2 + 1)^D * B^D ≤ b^g)
    (s : Finset (List ι)) (hs : s.card ≤ B) (hq : ∀ t ∈ s, t.length ≤ D)
    (p : List ι → ℤ) (hp : ∀ t ∈ s, |(p t:ℝ)| ≤ (b:ℝ)^g) :
    ∑ v ∈ terms (n^2) s, |coeff S p v| ≤ (b:ℝ)^(2*g) := by
  have hcard : (terms (n^2) s).card ≤ B * (n^2+1)^D :=
    (terms_card _ _ _ hq).trans (Nat.mul_le_mul_right _ hs)
  have hsum : ((terms (n^2) s).card:ℝ) * (B:ℝ)^D ≤ (b:ℝ)^g := by
    exact_mod_cast (Nat.mul_le_mul_right (B^D) hcard).trans hbudget
  rw [two_mul,pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (b:ℝ)^g))
  rw [← nsmul_eq_mul, ← sum_const, mul_sum]
  refine sum_le_sum fun v hv => ?_
  have hv' := (mem_terms.mp hv).1
  have hl : v.length ≤ D := by simpa only [List.length_map] using hq _ hv'
  have hB : (1:ℝ) ≤ B := by exact_mod_cast hS.pos
  rw [coeff, abs_mul]
  exact mul_le_mul (hp _ hv') ((hS.amplitude_le v).trans (pow_le_pow_right₀ hB hl))
    (abs_nonneg _) (by positivity)

theorem StreamBound.value_le (hS : StreamBound S B) (hb : 1 < b) (i : ι) :
    |(S i).x| ≤ 2 * (B:ℝ) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb.le
  have ht := (hS.tail i 0).trans (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hb'))
  have hu : |cut S 0 i| ≤ (B:ℝ) := by
    simp only [cut, Nat.zero_add, sum_range_one, abs_div,
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b) _)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ hb')).trans (hS.amp _ _)
  rw [← sub_add_cancel (S i).x (cut S 0 i), two_mul]
  exact (abs_add_le _ _).trans (add_le_add ht hu)

theorem StreamBound.cut_le (hS : StreamBound S B) (hb : 1 < b) (i : ι) (H : ℕ) :
    |cut S H i| ≤ 3 * (B:ℝ) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb.le
  have ht := (hS.tail i H).trans (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hb'))
  calc
    _ = |(S i).x - ((S i).x - cut S H i)| := by rw [sub_sub_cancel]
    _ ≤ 2*(B:ℝ) + B := (abs_sub _ _).trans (add_le_add (hS.value_le hb i) ht)
    _ = _ := by ring

private theorem value_prod_le (hS : StreamBound S B) (hb : 1 < b) (t : List ι) :
    |(t.map (fun i => (S i).x)).prod| ≤ (4 * (B:ℝ))^t.length := by
  induction t with
  | nil => simp
  | cons i t ih =>
    rw [List.map_cons, List.prod_cons, abs_mul, List.length_cons, pow_succ']
    exact mul_le_mul ((hS.value_le hb i).trans (by linarith [Nat.cast_nonneg (α := ℝ) B]))
      ih (abs_nonneg _) (by positivity)

/-- If every retained prefix contains at least `R` digits, the loss in
truncating a product is at most `(4B)^length` after multiplication by `b^R`. -/
theorem StreamBound.error_prod (hS : StreamBound S B) (hb : 1 < b) {H R : ℕ}
    (hlen : ∀ i, R ≤ (S i).len H) (t : List ι) :
    |(b:ℝ)^R * ((t.map (fun i => (S i).x)).prod - (t.map (cut S H)).prod)| ≤
      (4 * (B:ℝ))^t.length := by
  induction t with
  | nil => simp
  | cons i t ih =>
    have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb.le
    have hpos : (0:ℝ) < b := zero_lt_one.trans_le hb'
    have hi : |(b:ℝ)^R * ((S i).x - cut S H i)| ≤ (B:ℝ) := by
      rw [abs_mul, abs_of_pos (pow_pos hpos _)]
      have hh := (hS.tail i H).trans (div_le_div_of_nonneg_left
        (Nat.cast_nonneg _) (pow_pos hpos _) (pow_le_pow_right₀ hb' (hlen i)))
      exact (mul_le_mul_of_nonneg_left hh (pow_pos hpos _).le).trans
        (le_of_eq (mul_div_cancel₀ _ (pow_pos hpos _).ne'))
    let x := (t.map (fun j => (S j).x)).prod
    let y := (t.map (cut S H)).prod
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    calc
      _ = |(b:ℝ)^R * ((S i).x - cut S H i) * x +
          cut S H i * ((b:ℝ)^R * (x-y))| := by
        unfold x y
        congr 1
        ring
      _ ≤ (B:ℝ) * (4 * (B:ℝ))^t.length + (3 * (B:ℝ)) * (4 * (B:ℝ))^t.length := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul hi (value_prod_le hS hb t) (abs_nonneg _) (Nat.cast_nonneg _)
        · rw [abs_mul]
          exact mul_le_mul (hS.cut_le hb i H) ih (abs_nonneg _) (by positivity)
      _ = _ := by rw [pow_succ]; ring

private theorem total_error_le (hS : StreamBound S B) (hb : 1 < b) {H X : ℕ}
    (hlen : ∀ i, g + X ≤ (S i).len H) (hbudget : B * (4*B)^D ≤ b^g)
    (s : Finset (List ι)) (hs : s.card ≤ B) (hq : ∀ t ∈ s, t.length ≤ D) :
    ∑ t ∈ s, |(b:ℝ)^X * ((t.map (fun i => (S i).x)).prod - (t.map (cut S H)).prod)| ≤ 1 := by
  have hB : (1:ℝ) ≤ B := by exact_mod_cast hS.pos
  have hb' : (0:ℝ) < b := by exact_mod_cast (zero_lt_one.trans hb)
  have hcard : (s.card:ℝ) * (4 * (B:ℝ))^D ≤ (b:ℝ)^g := by
    exact_mod_cast (Nat.mul_le_mul_right ((4*B)^D) hs).trans hbudget
  apply le_of_mul_le_mul_left _ (pow_pos hb' g)
  rw [mul_one,mul_sum]
  refine le_trans ?_ hcard
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun t ht => ?_
  rw [← abs_of_pos (pow_pos hb' g), ← abs_mul, ← mul_assoc, ← pow_add]
  exact (hS.error_prod hb hlen t).trans (pow_le_pow_right₀ (by linarith) (hq t ht))

/-- Explicit replacement of the sum by its polynomial in finite prefixes. -/
theorem StreamBound.truncation (hS : StreamBound S B) (hb : 1 < b) {H X R : ℕ}
    (hlen : ∀ i, g + X ≤ (S i).len H) (hbudget : B * (4*B)^D ≤ b^g)
    (s : Finset (List ι)) (hs : s.card ≤ B) (hq : ∀ t ∈ s, t.length ≤ D)
    (hR : R ≤ X) (hg : 1 ≤ g) (p : List ι → ℤ)
    (hp : ∀ t ∈ s, |(p t : ℝ)| ≤ (b:ℝ)^g)
    (hval : |∑ t ∈ s, (p t : ℝ) * (t.map (fun i => (S i).x)).prod| * (b:ℝ)^X ≤ 1) :
    |(b:ℝ)^R * (∑ t ∈ s, (p t : ℝ) * (t.map (cut S H)).prod)| ≤ (b:ℝ)^(2*g) := by
  have hn := total_error_le hS hb hlen hbudget s hs hq
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  let v (t : List ι) := (t.map (fun i => (S i).x)).prod
  let w (t : List ι) := (t.map (cut S H)).prod
  let V := ∑ t ∈ s, (p t : ℝ) * v t
  let W := ∑ t ∈ s, (p t : ℝ) * w t
  have herr : |(b:ℝ)^X * (V-W)| ≤ (b:ℝ)^g := by
    unfold V W
    rw [← sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hn (show (0:ℝ) ≤ (b:ℝ)^g by positivity)).trans
      (le_of_eq (mul_one _)))
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    change |(b:ℝ)^X * ((p t:ℝ) * v t - (p t:ℝ) * w t)| ≤
      (b:ℝ)^g * |(b:ℝ)^X * (v t - w t)|
    rw [← mul_sub,mul_left_comm,abs_mul]
    exact mul_le_mul_of_nonneg_right (hp t ht) (abs_nonneg _)
  have hb2 : (2:ℝ) ≤ (b:ℝ)^g := by
    exact le_trans (show (2:ℝ) ≤ b by exact_mod_cast hb)
      (by simpa using pow_le_pow_right₀ hb'.le hg)
  have hv : |(b:ℝ)^X * V| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^X),mul_comm]
    exact hval
  change |(b:ℝ)^R * W| ≤ _
  calc
    _ ≤ |(b:ℝ)^X * W| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^X),
        abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^R)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb'.le hR) (abs_nonneg _)
    _ = |(b:ℝ)^X * V - (b:ℝ)^X * (V-W)| := by rw [mul_sub,sub_sub_cancel]
    _ ≤ 1 + (b:ℝ)^g := (abs_sub _ _).trans (add_le_add hv herr)
    _ ≤ _ := by rw [two_mul,pow_add]; nlinarith

/-- At any admissible scale, a small value forces exact cancellation of
the isolated group. All separation assumptions concern just that scale. -/
theorem effective_force [Fintype ι] [DecidableEq ι] (S : ι → Stream b) (hb : 1 < b)
    {B D L M n T : ℕ} (hS : StreamBound S B) (hL : 1 ≤ L)
    (hn : forceThreshold B D L (Fintype.card ι) ≤ n)
    (hlen : ∀ i, (M+10)*(n*b^n) ≤ (S i).len (n^2))
    (s : Finset (List ι)) (hs : s.card ≤ B) (hq : ∀ t ∈ s, t.length ≤ D)
    (F : Finset (List (ι × ℤ)))
    (hrel : let g := (n*b^n)/L
            let m := F.image (realize S n)
            T + 10*g ≤ M*(n*b^n) ∧ Set.InjOn (realize S n) ↑F ∧ m ⊆ terms (n^2) s ∧
            (∀ i ∈ m, T ≤ cost S i ∧ cost S i ≤ T + 2*g) ∧
            (∀ i ∈ terms (n^2) s, i ∉ m → cost S i + 8*g ≤ T ∨ T + 10*g ≤ cost S i))
    (p : List ι → ℤ) (hp : ∀ t ∈ s, |(p t : ℝ)| ≤ (b:ℝ)^((n*b^n)/L))
    (hval : |∑ t ∈ s, (p t : ℝ) * (t.map (fun i => (S i).x)).prod| * (b:ℝ)^(M*(n*b^n)) ≤ 1) :
    ∑ v ∈ F, coeff S p (realize S n v) / (b:ℝ)^target S v n = 0 := by
  obtain ⟨hg, hden, hsize, htr⟩ := force_budget hb hL hn
  obtain ⟨hR, hi, hsub, hmid, hsep⟩ := hrel
  obtain ⟨d, hd, hdb, hc⟩ := hS.clear hb hden s hq p
  have hlen' (i : ι) : (n*b^n)/L + M*(n*b^n) ≤ (S i).len (n^2) := by
    apply le_trans _ (hlen i)
    rw [Nat.add_mul]
    have := Nat.div_le_self (n*b^n) L
    omega
  have hsmall := hS.truncation hb hlen' htr s hs hq hR hg p hp hval
  rw [expansion S] at hsmall
  have hf := force_zero hb hd hdb hg _ _ (coeff S p) (cost S) hsub hc
    (hS.size hsize s hs hq p hp) hmid hsep hsmall
  rw [sum_image hi] at hf
  exact hf

end PolySeam

#print axioms PolySeam.effective_force
