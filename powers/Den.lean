module
public import Setup

@[expose] public section

/-! # A common denominator for finite seams

Each continuation uses one factor of the product. Squaring lets the
two continuations at a seam be cleared independently.
-/

open Finset
noncomputable section
namespace PowerSeam

def rowDen (c N : ℕ) : ℕ :=
  (∏ r ∈ range (c*N+1), (10^(r+1)-1 : ℕ)^c)^2

theorem common_pos (c N : ℕ) : 0 < rowDen c N := by
  unfold rowDen
  refine pow_pos (Finset.prod_pos ?_) _
  intro r _
  exact pow_pos (Nat.sub_pos_of_lt
    (one_lt_pow₀ (by decide : 1 < (10:ℕ)) (Nat.succ_ne_zero r))) _

theorem den_log (c N d : ℕ) :
    rowDen c N ^ d ≤ 10^((c*N+1)*c*(c*N+1)*2*d) := by
  rw [pow_mul (10:ℕ) _ d]
  apply Nat.pow_le_pow_left
  unfold rowDen
  rw [pow_mul (10:ℕ) _ 2]
  apply Nat.pow_le_pow_left
  have h := prod_le_pow_card (range (c*N+1)) (fun j => (10^(j+1)-1 : ℕ)^c)
    (10^((c*N+1)*c)) (by
      intro i hi
      rw [pow_mul (10:ℕ) _ c]
      exact Nat.pow_le_pow_left ((Nat.sub_le _ _).trans
        (Nat.pow_le_pow_right (by decide) (mem_range.mp hi))) _)
  rwa [card_range, ← pow_mul] at h

theorem den_coeff (P : DataSet) (n c N : ℕ) (hc : n-1+2 ≤ c)
    (h : Fin (c*N+1)) :
    ∃ z : ℤ, (rowDen c N : ℝ) * coeff P n h.val = (z:ℝ) := by
  let R : ℕ := ∏ r ∈ range (c*N+1), (10^(r+1)-1 : ℕ)^c
  have clearOne (k : ℕ) (hk : k < c*N+1) :
      ∃ t : ℕ, (R:ℚ) = denom (n-1) k * (t:ℚ) := by
    have hd : (10^(k+1)-1 : ℕ)^c ∣ R :=
      Finset.dvd_prod_of_mem (fun r : ℕ => (10^(r+1)-1 : ℕ)^c) (mem_range.mpr hk)
    have hm : (10^(k+1)-1 : ℕ)^(n-1+2) ∣ (10^(k+1)-1 : ℕ)^c := by
      refine ⟨(10^(k+1)-1 : ℕ)^(c-(n-1+2)), ?_⟩
      rw [← pow_add, Nat.add_sub_of_le hc]
    obtain ⟨t,ht⟩ := dvd_trans hm hd
    refine ⟨t, ?_⟩
    rw [ht, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, denom]
  obtain ⟨h,hh⟩ := h
  change ∃ z : ℤ, ((R^2 : ℕ) : ℝ) * ((P (n-1)).u h : ℝ) = (z:ℝ)
  cases h with
  | zero =>
    obtain ⟨z,hz⟩ := (P (n-1)).firstDen
    obtain ⟨a,ha⟩ := clearOne 0 (by omega)
    refine ⟨z * (a:ℤ) * (R:ℤ), ?_⟩
    have he : ((R^2 : ℕ) : ℚ) * (P (n-1)).u 0 = ((z * (a:ℤ) * (R:ℤ) : ℤ) : ℚ) := by
      simp only [Nat.cast_pow, Int.cast_mul, Int.cast_natCast, ← hz, ha]
      ring
    exact_mod_cast he
  | succ k =>
    obtain ⟨z,hz⟩ := (P (n-1)).nextDen k
    obtain ⟨a,ha⟩ := clearOne k (by omega)
    obtain ⟨b,hb⟩ := clearOne (k+1) hh
    refine ⟨z * (a:ℤ) * (b:ℤ), ?_⟩
    have he : ((R^2 : ℕ) : ℚ) * (P (n-1)).u (k+1) =
        ((z * (a:ℤ) * (b:ℤ) : ℤ) : ℚ) := by
      simp only [Nat.cast_pow, Int.cast_mul, Int.cast_natCast, ← hz]
      rw [sq]
      calc
        _ = (denom (n-1) k * (a:ℚ)) * (denom (n-1) (k+1) * (b:ℚ)) *
            (P (n-1)).u (k+1) := by rw [← ha, ← hb]
        _ = _ := by ring
    exact_mod_cast he

end PowerSeam
end

#print axioms PowerSeam.common_pos
#print axioms PowerSeam.den_log
#print axioms PowerSeam.den_coeff
