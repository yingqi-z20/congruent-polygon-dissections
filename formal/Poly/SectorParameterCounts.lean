module

public import Poly.SectorTable
public import Poly.SectorLiftPair

@[expose] public section

/-! Area coefficients of opposite sector pairs. The sector numbers in
slot use the end radius, so states j and j+1 describe slot j+1. No
half-turn pairing of the original motions is assumed. -/

noncomputable section
namespace Poly.Lift.Restrict

variable {d k : ℕ} {T : Template} {A : Fin k → Move}

def number (d : ℕ) (A : Fin k → Move) (o : Bool) (j : ℕ) (b : Bool) :=
  (Finset.univ.filter fun i => (A i).turn ≡ j [MOD d] ∧ ((A i).flip ^^ o) = b).card

def coeff (d : ℕ) (A : Fin k → Move) (o : Bool) (j : ℕ) (b : Bool) :=
  number d A o j b + number d A o (j+1) (!b)

private theorem number_period (d : ℕ) (A : Fin k → Move) (o b : Bool) :
    number d A o d b = number d A o 0 b := by
  unfold number
  congr 1
  ext i
  rw [Finset.mem_filter,Finset.mem_filter]
  simp [Nat.ModEq]

private theorem number_shift (d : ℕ) (A : Fin k → Move) (o b : Bool) :
    ∑ j ∈ Finset.range d, number d A o (j+1) b = ∑ j ∈ Finset.range d, number d A o j b := by
  have e := (Finset.sum_range_succ' (fun j => number d A o j b) d).symm.trans
    (Finset.sum_range_succ _ _)
  rw [number_period] at e
  exact Nat.add_right_cancel e

private theorem number_both (d : ℕ) (A : Fin k → Move) (o b : Bool) (j : ℕ) :
    number d A o j b + number d A o j (!b) =
      ∑ i, if (A i).turn ≡ j [MOD d] then 1 else 0 := by
  rw [number,number,Finset.card_filter,Finset.card_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases b <;> cases h : ((A i).flip ^^ o) <;> simp

theorem coeff_sum (hd : 2 ≤ d) (A : Fin k → Move) (o b : Bool) :
    ∑ j ∈ Finset.range d, coeff d A o j b = k := by
  unfold coeff
  rw [Finset.sum_add_distrib,number_shift,← Finset.sum_add_distrib]
  simp_rw [number_both]
  rw [Finset.sum_comm]
  have e (i : Fin k) :
      (∑ j ∈ Finset.range d, if (A i).turn ≡ j [MOD d] then 1 else 0) = 1 := by
    let r := (A i).turn % d
    have hr : r < d := Nat.mod_lt _ (by omega)
    rw [Finset.sum_eq_single r]
    · exact ite_eq_left (Nat.mod_modEq _ _).symm
    · intro j hj hj'
      apply ite_eq_right
      intro he
      exact hj' (((Nat.mod_modEq _ _).trans he).eq_of_lt_of_lt hr (Finset.mem_range.mp hj)).symm
    · exact fun h => (h (Finset.mem_range.mpr hr)).elim
  simp_rw [e]
  simp

theorem line_coeff (hd : 2 ≤ d) (ht : Tiles d T A) {lo hi : ℝ} {sign o : Bool}
    {D : Field} (h : ∀ j b, count (D j) b = (table d A lo hi sign o).num d j b) (j : ℕ) :
    line (D j) (D (j+1)) = (coeff d A o j false,coeff d A o j true) := by
  simp only [line,h,num_eq hd ht,coeff,number,Bool.not_true,Bool.not_false]

end Poly.Lift.Restrict
