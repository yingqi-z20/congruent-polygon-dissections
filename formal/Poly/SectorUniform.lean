module

public import Poly.SectorState

@[expose] public section

/-! With constant state size L all area lines pass through (1/2,L/2).
Two distinct lines force that intersection, contrary to the range of r.
Periodicity is unnecessary for this particular obstruction. -/

namespace Poly.Lift.Restrict

private theorem count_length (U : State) : count U false + count U true = U.length := by
  induction U with
  | nil => rfl
  | cons a U ih =>
    unfold count at *
    simp at ih
    cases h : a.2.2 <;> simp [h] <;> omega

theorem uniform_impossible {D : Field} {r α : ℝ} (hp : Parameter D r α)
    (_hc : ∃ n : ℕ, 0 < n ∧ ∀ j, D (j+n) = D j)
    (hu : ∀ j, (D j).length = (D (j+1)).length) : False := by
  let L := (D 0).length
  let F j := line (D j) (D (j+1))
  have hl (i) : (D i).length = L := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hu i).symm.trans ih
  have hs (i) : ((F i).1:ℝ) + (F i).2 = 2*L := by
    have e : (F i).1 + (F i).2 = 2*L := by
      dsimp only [F,line]
      have h₁ := (count_length (D i)).trans (hl i)
      have h₂ := (count_length (D (i+1))).trans (hl (i+1))
      omega
    exact_mod_cast e
  have he (i) : (F i).2 + α*((F i).1 - (F i).2 : ℝ) = 2*r := hp.eqn i
  obtain ⟨i,j,hij⟩ := hp.diff
  have hn : ((F i).2:ℝ) ≠ (F j).2 := by
    intro h
    apply hij
    exact Prod.ext (Nat.cast_injective (R := ℝ) (show ((F i).1:ℝ) = (F j).1 by
      linarith [hs i,hs j])) (Nat.cast_injective (R := ℝ) h)
  have ha : 1-2*α = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
    rw [zero_mul]
    linear_combination he i - he j - α*(hs i - hs j)
  have hl' : (L:ℝ) = 2*r := by
    linear_combination he i - (hs i)/2 + (((F i).1:ℝ) - (F i).2)/2 * ha
  have ll : 2 < L := by exact_mod_cast (show (2:ℝ) < L by linarith [hp.lo])
  have lh : L < 4 := by exact_mod_cast (show (L:ℝ) < 4 by linarith [hp.hi])
  exact hp.ne3 (hl'.symm.trans (by norm_num [show L = 3 by omega]))

end Poly.Lift.Restrict
