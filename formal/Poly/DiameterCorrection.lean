module

public import Poly.DiameterResidual
public import Poly.DiameterAverage

@[expose] public section

/-! Vanishing of the stable residual after symmetrisation and integrality
of each corrected angular summand. -/

noncomputable section
namespace Poly.Diam
open Hepta Set Complex Function Common Denom
open scoped ComplexConjugate

variable {n k : ℕ} {d : ℂ} {P : Set ℂ}

theorem face_ev_zero (hn : 5 ≤ n) (ho : Odd n) (hb : Body (frame n 1)) (y : Circle)
    (w : ℂ → ℂ) (hw : ∀ a b, Intg a → Intg b →
      foot ((y : ℂ)*(root n-1)) a = foot ((y : ℂ)*(root n-1)) b → w a = w b) :
    ev ((y : ℂ)*(root n-1)) w (frame n 1) = 0 := by
  let d := (y : ℂ)*(root n-1)
  have hd : d ≠ 0 := mul_ne_zero (Circle.coe_ne_zero _)
    (sub_ne_zero.mpr ((root_primitive ho.pos).ne_one (by omega)))
  have hf : foot d d = 0 := by simp [foot, hd]
  have hr := root_intg ho.pos (root_primitive ho.pos).pow_eq_one
  unfold ev
  rw [tip_frame_eval hn ho hb]
  split
  · rename_i hy
    have hi := root_intg ho.pos hy
    apply sub_eq_zero.mpr (hw _ _ (hi.mul hr) hi ?_)
    rw [← sub_eq_zero, ← foot_sub, ← mul_sub_one]
    exact hf
  split
  · rename_i hy
    have hi := root_intg ho.pos hy
    apply sub_eq_zero.mpr (hw _ _ (hi.mul hr) hi ?_)
    rw [← sub_eq_zero, ← foot_sub, ← mul_sub_one, neg_mul, foot_neg]
    exact neg_eq_zero.mpr hf
  rfl

namespace Reps
variable (R : Reps n) (S : Table n k)

theorem residual_avg_zero (hn : 5 ≤ n) (ho : Odd n) (y : Circle) :
    avg n (ev ((y:ℂ)*(root n-1)) (R.residual ((y:ℂ)*(root n-1)))) S.Q = 0 := by
  have hd : (y:ℂ)*(root n-1) ≠ 0 := mul_ne_zero (Circle.coe_ne_zero _)
    (sub_ne_zero.mpr ((root_primitive ho.pos).ne_one (by omega)))
  apply S.avg_zero hn ho (R.residual_stable hd)
  · exact face_ev_zero hn ho (S.body ho.pos) y _ (fun _ _ => R.residual_same hd)
  · rw [ev_opp]
    apply face_ev_zero hn ho (S.body ho.pos) y
    intro a b ha hb he
    exact R.residual_same hd ha.neg hb.neg (by rw [foot_neg, foot_neg, he])

def adjusted (d : ℂ) (z : ℂ) := areaWeight d z - R.correction z

theorem adjusted_slice (hd : d ≠ 0) (hp : Region P) :
    ev d (R.adjusted d) P - ev d (R.residual d) P ∈ budget n := by
  rw [← ev_sub hp hd]
  unfold ev
  rw [finsum_eq_sum _ (finite_ev hp hd _)]
  exact (budget n).sum_mem fun z _ => (budget n).zsmul_mem (R.residual_good d z) _

/-- Each direction contributes a controlled value before any division
by the order of the group. -/
theorem adjusted_avg (hn : 5 ≤ n) (ho : Odd n) (y : Circle) :
    avg n (ev ((y:ℂ)*(root n-1)) (R.adjusted ((y:ℂ)*(root n-1)))) S.Q ∈ budget n := by
  have hd : (y:ℂ)*(root n-1) ≠ 0 := mul_ne_zero (Circle.coe_ne_zero _)
    (sub_ne_zero.mpr ((root_primitive ho.pos).ne_one (by omega)))
  rw [← sub_zero (avg _ _ _), ← R.residual_avg_zero S hn ho y, avg, avg, ← Finset.sum_sub_distrib]
  exact (budget n).sum_mem fun _ _ => R.adjusted_slice hd (S.shape.image _)

theorem adjusted_total (hd : d ≠ 0) (hp : Region P) :
    (∑ᶠ y : Circle, ev ((y:ℂ)*d) (R.adjusted ((y:ℂ)*d)) P) = totalArea d P := by
  have hx (y : Circle) : ev ((y:ℂ)*d) (R.adjusted ((y:ℂ)*d)) P =
      ev ((y:ℂ)*d) (areaWeight ((y:ℂ)*d)) P - ev ((y:ℂ)*d) R.correction P :=
    ev_sub hp (mul_ne_zero (Circle.coe_ne_zero y) hd) _ _
  simp_rw [hx]
  rw [finsum_sub_distrib (ev_finite_angle hp hd areaWeight)
    (ev_finite_angle hp hd (fun _ => R.correction))]
  have hc : (∑ᶠ y : Circle, ev ((y:ℂ)*d) R.correction P) = 0 := tip_weight_all hp hd _
  rw [hc, sub_zero]
  rfl

end Reps
end Poly.Diam
