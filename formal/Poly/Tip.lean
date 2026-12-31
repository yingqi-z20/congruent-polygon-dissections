module

public import Poly.TipCone
public import Poly.TipSweep
public import Poly.DiameterSum

@[expose] public section

/-! At a fixed point the endpoint contributions of all line directions
cancel. Parametrizing by a circle counts each unoriented direction twice. -/

noncomputable section
namespace Poly
open Hepta Set Complex Function Filter Topology
open scoped Real

namespace TipSweep
variable {P : Set ℂ} {d : ℂ}

def mark (P : Set ℂ) (z w : ℂ) : ℤ := bit (Touch P z w (w*I))

private theorem rotation_continuous (d : ℂ) :
    Continuous (fun t : ℝ => (Circle.exp t : ℂ)*d) := by
  simp only [Circle.coe_exp]
  fun_prop

private theorem sine_ratio (hd : d ≠ 0) (a b : ℝ) :
    (((Circle.exp b : ℂ)*d)/((Circle.exp a : ℂ)*d)).im = Real.sin (b-a) := by
  rw [mul_div_mul_right _ _ hd, Circle.coe_exp,Circle.coe_exp,← exp_sub,← sub_mul,
    ← ofReal_sub,exp_ofReal_mul_I_im]

private theorem right_mark (hp : Region P) (z : ℂ) (hd : d ≠ 0) (a : ℝ) :
    ∀ᶠ b in 𝓝[>] a, mark P z ((Circle.exp b : ℂ)*d) = mark P z ((Circle.exp a : ℂ)*d) := by
  have hn := mul_ne_zero (Circle.coe_ne_zero (Circle.exp a)) hd
  have ht := (rotation_continuous d).continuousAt.tendsto.eventually
    (TipCone.locally hp z hn (left_ne hn))
  have hu : a < a + π := lt_add_of_pos_right _ Real.pi_pos
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds ht,
    Ioo_mem_nhdsGT hu] with b hb hb'
  unfold mark
  apply congrArg bit
  apply propext
  apply hb
  rw [sine_ratio hd,mul_comm _ I,mul_div_cancel_right₀ _ hn,I_im,mul_one]
  exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hb'.1) (by linarith [hb'.2])

private theorem left_mark (hp : Region P) (z : ℂ) (hd : d ≠ 0) (a : ℝ) :
    ∀ᶠ b in 𝓝[<] a, mark P z ((Circle.exp b : ℂ)*d) =
      mark P z ((Circle.exp a : ℂ)*d) - jump P z ((Circle.exp a : ℂ)*d) := by
  have hn := mul_ne_zero (Circle.coe_ne_zero (Circle.exp a)) hd
  have ht := (rotation_continuous d).continuousAt.tendsto.eventually
    (TipCone.locally hp z hn (right_ne hn))
  have hu : a - π < a := sub_lt_self _ Real.pi_pos
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds ht,
    Ioo_mem_nhdsLT hu] with b hb hb'
  unfold mark jump
  rw [sub_sub_cancel]
  apply congrArg bit
  apply propext
  apply hb
  rw [sine_ratio hd,neg_div,neg_im,mul_comm _ I,mul_div_cancel_right₀ _ hn,I_im,
    mul_neg_one,neg_pos]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hb'.2) (by linarith [hb'.1])

/-- The negative of the number of occupied left sides at the two antipodal
rays. Its signed jump is exactly the endpoint coefficient. -/
def state (P : Set ℂ) (z d : ℂ) (y : Circle) : ℤ :=
  -(mark P z ((y:ℂ)*d) + mark P z ((y:ℂ)*(-d)))

theorem right_state (hp : Region P) (z : ℂ) (hd : d ≠ 0) (a : ℝ) :
    ∀ᶠ b in 𝓝[>] a, state P z d (Circle.exp b) = state P z d (Circle.exp a) := by
  filter_upwards [right_mark hp z hd a,right_mark hp z (neg_ne_zero.mpr hd) a] with b hb hb'
  unfold state
  rw [hb,hb']

theorem left_state (hp : Region P) (z : ℂ) (hd : d ≠ 0) (a : ℝ) :
    ∀ᶠ b in 𝓝[<] a, state P z d (Circle.exp b) =
      state P z d (Circle.exp a) - tip P z ((Circle.exp a : ℂ)*d) := by
  filter_upwards [left_mark hp z hd a,left_mark hp z (neg_ne_zero.mpr hd) a] with b hb hb'
  unfold state tip
  rw [hb,hb',mul_neg]
  abel

end TipSweep

/-- Pointwise boundary of the oriented boundary is zero, expressed through
the angular sum of the tips. This includes internal seams and all vertices. -/
theorem tip_angular {P : Set ℂ} (hp : Region P) {d : ℂ} (hd : d ≠ 0) (z : ℂ) :
    (∑ᶠ y : Circle, tip P z ((y:ℂ)*d)) = 0 :=
  TipSweep.total _ _ (tip_finite_angle_at hp hd z)
    (TipSweep.right_state hp z hd) (TipSweep.left_state hp z hd)

end Poly
