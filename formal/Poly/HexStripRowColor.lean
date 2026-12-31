module

public import Poly.HexStripTemplate

@[expose] public section

/-! Alternating area of one whole strip, expressed in terms of the
prototype and the four coordinates of its marked end. -/

noncomputable section
namespace Poly.HexStrip.Rows
variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData}

/-- Low endpoint of the sweep interval, measured before halving. -/
def PerpData.low (D : R.PerpData) (s : Fin k) :=
  if R.orient s = 1 then D.pos s 0 (R.axis s) else D.pos s 0 (R.axis s) - D.H

namespace EvenData
variable (E : EvenData D)

include E in
theorem sweep_flip (s : Fin k) (t : ℕ) :
    R.orient s * (β (D.pos s t (R.axis s) + R.orient s * D.H) -
      β (D.pos s t (R.axis s))) = χ (D.low s) := by
  have hh := E.hH
  rw [E.fixed_axis,PerpData.low]
  rcases R.orient_cases s with e|e <;> rw [e] <;>
    simp only [χ,β,ite_true,one_mul,neg_one_mul] <;> norm_num <;> omega

include E in
private theorem charge_step (s : Fin k) (l : Fin m) :
    2 * D.charge color s l =
      stripe (R.axis s) * χ (D.low s) *
      (R.sense s * χ (D.pos s l.val (R.axis s + 2))) *
      (cross (D.pos s l.val) (R.axis s) - cross (D.pos s (l.val+1)) (R.axis s)) := by
  have hf := color_face (R.leg_ne s l) (D.pos s l.val)
    (R.orient s * D.H) (R.sense s * turnSign (R.axis s) (R.A.V (s,l)) * E.a l)
  dsimp only at hf
  rw [← E.toLattice.pos_next s l,← D.top_eq s l.val,← D.top_eq s (l.val+1)] at hf
  rw [PerpData.charge,PerpData.diff,PerpData.diff,mul_left_comm (2:ℤ),hf,
    ← E.sweep_flip s l.val]
  ring

private theorem opp_charge (s : Fin k) (l : Fin m) :
    2 * D.charge color s l =
      (-stripe (R.axis s) * turnSign (R.axis s) (R.axis s + 2) *
        χ (D.low s) * χ (D.pos s E.mark (R.axis s + 2))) *
      (χ (E.distMark 2 l.val) *
        (cross (D.pos s l.val) (R.axis s) - cross (D.pos s (l.val+1)) (R.axis s))) := by
  rw [E.charge_step]
  rcases R.leg_case s l with h|h
  · rw [E.opposite_sign s l.val l.isLt.le (E.even_opposite s l h).1]
    ring
  · have e : cross (D.pos s (l.val+1)) (R.axis s) = cross (D.pos s l.val) (R.axis s) := by
      rw [E.toLattice.pos_next s l,cross,cross,move,move,h,
        ite_eq_right ((show ∀ i : Dir, i+1 ≠ i+2 by decide) _),
        ite_eq_right ((show ∀ i : Dir, i+3 ≠ i+2 by decide) _),add_zero,add_zero]
    rw [e,sub_self,mul_zero,mul_zero,mul_zero]

def axisColor (i : Dir) : ℤ := -stripe i * turnSign i (i+2) * E.K

def startingSign (s : Fin k) : ℤ :=
  χ (D.low s) * χ (D.pos s E.mark (R.axis s + 2)) * cross (D.pos s E.mark) (R.axis s)

theorem row_color (s : Fin k) :
    ∑ l, D.charge color s l = E.axisColor (R.axis s) * E.startingSign s := by
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  rw [Finset.mul_sum]
  simp_rw [E.opp_charge s]
  rw [← Finset.mul_sum,E.template]
  unfold axisColor startingSign
  ring

theorem odd_color (i : Dir) : Odd (E.axisColor i) := by
  unfold axisColor stripe turnSign
  exact Odd.mul (by split_ifs <;> norm_num [Int.odd_iff]) E.odd_K

end EvenData
end Poly.HexStrip.Rows
