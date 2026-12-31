module

public import Poly.WindingBasic

@[expose] public section

/-! The endpoint potential depends only on the unoriented direction.
An edge count vanishes when the endpoints lie on the same side of the
vertical test line. Otherwise its sign is the crossing direction. -/

noncomputable section
namespace Poly.Winding
open Set Complex

variable {a b c d e z : ℂ}

private theorem vertical_iff (hd : d ≠ 0) (he : e ≠ 0) (h : det d e = 0) :
    d.re = 0 ↔ e.re = 0 := by
  unfold det at h
  constructor
  · intro hr
    rw [hr,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at h
    exact h.resolve_left (fun hi => hd (Complex.ext hr hi))
  · intro hr
    rw [hr,mul_zero,sub_zero,mul_eq_zero] at h
    exact h.resolve_right (fun hi => he (Complex.ext hr hi))

theorem weight_parallel (hd : d ≠ 0) (he : e ≠ 0) (h : det d e = 0) (z p : ℂ) :
    weight z d p = weight z e p := by
  have hv := vertical_iff hd he h
  by_cases h₁ : d.re = 0
  · simp [weight,h₁,hv.mp h₁]
  have h₂ : e.re ≠ 0 := mt hv.mpr h₁
  have heq : d.re^2 * (e.re * det e (z-p)) = e.re^2 * (d.re * det d (z-p)) := by
    unfold det at h ⊢
    linear_combination -(d.re * e.re * (z-p).re) * h
  have hs : 0 < d.re * det d (z-p) ↔ 0 < e.re * det e (z-p) := by
    constructor
    · intro hpos
      exact (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero h₁)).mp
        (heq.symm ▸ mul_pos (sq_pos_of_ne_zero h₂) hpos)
    · intro hpos
      exact (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero h₂)).mp
        (heq ▸ mul_pos (sq_pos_of_ne_zero h₁) hpos)
  simp only [weight,hs]

theorem det_translate (a b z : ℂ) : det (b-a) (z-b) = det (b-a) (z-a) := by
  simp only [det,sub_re,sub_im]
  ring

theorem edge_same (h : a.re < z.re ↔ b.re < z.re) : edge z a b = 0 := by
  simp only [edge,weight,det_translate,h,sub_self]

def hit (x : ℝ) : ℤ := if 0 < x then 1 else 0

theorem edge_right (ha : a.re < z.re) (hb : z.re < b.re) :
    edge z a b = hit (det (b-a) (z-a)) := by
  have hd : 0 < b.re-a.re := sub_pos.mpr (ha.trans hb)
  simp [edge,weight,hit,ha,hb.not_gt,mul_pos_iff_of_pos_left hd]

theorem edge_left (ha : z.re < a.re) (hb : b.re < z.re) (hn : det (b-a) (z-a) ≠ 0) :
    edge z a b = hit (det (b-a) (z-a)) - 1 := by
  have hd : b.re-a.re < 0 := sub_neg.mpr (hb.trans ha)
  rcases lt_or_gt_of_ne hn with h|h
  · simp [edge,weight,hit,ha.not_gt,hb,det_translate,h.not_gt,mul_pos_of_neg_of_neg hd h]
  · simp [edge,weight,hit,ha.not_gt,hb,det_translate,h,(hb.trans ha).le]

end Poly.Winding
