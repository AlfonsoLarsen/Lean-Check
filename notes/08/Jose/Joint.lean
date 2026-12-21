module
public import Jose.Main

@[expose] public section

/-! The unweighted reset indicator has degree zero. It can be retained in
every group, in addition to all the orders of the original survivor series. -/
noncomputable section
namespace Jose

def resetValue (B : ℕ) (p : Step) : ℝ :=
  ∑' k, (1/(B:ℝ)) ^ u p.val k

def joint (B : ℕ) (i : Step × ℕ) : ℝ :=
  match i.2 with
  | 0 => resetValue B i.1
  | s+1 => jet B (i.1, s)

private theorem joint_transfer (B : ℕ) (hB : 2 ≤ B) (i : Step × ℕ) :
    ∃ (c : ℚ) (W : Polynomial ℚ), W ≠ 0 ∧ W.natDegree = i.2 ∧
      joint B i = (c : ℝ) + ∑' k, (↑(W.eval (u i.1.val k : ℚ) : ℚ) : ℝ) *
        (1/(B:ℝ)) ^ u i.1.val k := by
  rcases i with ⟨p, _ | s⟩
  · refine ⟨0,1,one_ne_zero,Polynomial.natDegree_one,?_⟩
    simp [joint, resetValue]
  · obtain ⟨c,W,hw,h⟩ := josephus_transfer p.val B s p.property hB
    exact ⟨c,W,fun e => by simp [e] at hw,hw,h⟩

theorem joint_bound (B : ℕ) (hB : 2 ≤ B) : Bound (joint B) := by
  choose c W hw hd hv using joint_transfer B hB
  rw [funext hv]
  exact josephus_weights Prod.fst W c hw
    (fun i j h h' => Prod.ext h ((hd i).symm.trans (h'.trans (hd j)))) B hB

theorem joint_independent (B : ℕ) (hB : 2 ≤ B) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i : Step × ℕ => (joint B i : ℂ)) :=
  indep_complex (indep_of_bound _ (joint_bound B hB))

theorem joint_with_liouville (B : ℕ) (hB : 2 ≤ B) (y : ℝ) (hy : Liouville y) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i : Option (Step × ℕ) => ((Option.elim i y (joint B) : ℝ) : ℂ)) :=
  indep_complex (indep_liouville _ (joint_bound B hB) y hy)

end Jose
