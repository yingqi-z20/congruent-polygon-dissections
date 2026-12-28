module
public import Hepta.HighPrimitive

@[expose] public section
noncomputable section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate

open Set
variable {ρ x y : ℂ}


namespace Compass
variable (h : Compass ρ)
include h

theorem sine : 0 < |(ρ^3).im| := by
  have ht := sq_norm_sub_sq_re (ρ^3)
  rw [h.un] at ht
  obtain ⟨ha,hb⟩ := h.halfbounds
  exact abs_pos.mpr (by intro he; rw [he] at ht; nlinarith)

theorem wings (hx : 1+x ∈ frame 7 1) :
    ((ρ^3)*x).re ≤ 0 ∧ (conj (ρ^3)*x).re ≤ 0 := by
  have ha : (ρ^3*(1+x)).re ≤ (ρ^3).re := h.cap hx 0
  have hb : (ρ^39*(1+x)).re ≤ (ρ^3).re := h.cap hx 6
  rw [h.reverse 39 3 rfl] at hb
  simp only [mul_add,mul_one,add_re,conj_re] at ha hb
  exact ⟨by linarith,by linarith⟩

theorem depth (hx : 1+x ∈ frame 7 1) :
    |(ρ^3).im| * ‖x‖ ≤ -x.re := by
  obtain ⟨ha,hb⟩ := h.wings hx
  simp only [mul_re,conj_re,conj_im] at ha hb
  have ht := h.halfbounds.1
  have hx₀ : x.re ≤ 0 := nonpos_of_mul_nonpos_right (by linarith only [ha,hb]) ht
  have hu : ((ρ^3).im*x.im)^2 ≤ ((ρ^3).re*x.re)^2 := by
    have hu := mul_nonneg (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)
    linarith
  apply le_of_sq_le_sq _ (neg_nonneg.mpr hx₀)
  have hs := sq_norm_sub_sq_re (ρ^3)
  rw [h.un] at hs
  rw [mul_pow,sq_abs]
  have hw := sq_norm_sub_sq_re x
  linarith only [hu,congrArg (fun a => a*x.re^2) hs,congrArg (fun a => (ρ^3).im^2*a) hw]

theorem arc_separate {u v z : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) (hz : z ≠ 0)
    (hx : 1+u*z ∈ frame 7 1) (hy : 1+v*(-z) ∈ frame 7 1) :
    2*|(ρ^3).im| ≤ ‖u-v‖ := by
  have ha := h.depth hx
  have hb := h.depth hy
  rw [norm_mul,hu,one_mul] at ha
  rw [norm_mul,hv,one_mul,norm_neg,mul_neg,neg_re] at hb
  have hm := neg_le_abs ((u-v)*z).re |>.trans (abs_re_le_norm ((u-v)*z))
  rw [norm_mul,sub_mul,sub_re] at hm
  exact le_of_mul_le_mul_right (by linarith only [ha,hb,hm]) (norm_pos_iff.mpr hz)

end Compass
end Hepta.Q42

