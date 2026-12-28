module
public import Hepta.SunRadius

@[expose] public section
noncomputable section
namespace Hepta.Mix
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap


theorem sun_project {c r s : ℝ} (hw : (c:ℂ)+ray s*r∈Hepta.frame 7 1) :
    r*Real.cos ((s-1/7)*pi)≤(1-c)*Real.cos (1/7*pi) := by
  have hh := (h.wings (x:=(c:ℂ)+ray s*r-1) (by rwa [add_sub_cancel])).2
  rw [rho_ray,show (↑(3:ℕ):ℝ)/21=1/7 by norm_num,← ray_neg,mul_sub,mul_one,mul_add,
    ← mul_assoc,← ray_add,sub_re,add_re,mul_re,mul_re,ofReal_re,ofReal_re,ofReal_im,ofReal_im,
    mul_zero,mul_zero,sub_zero,sub_zero,ray_real,ray_real,show -(1/7)+s=s-1/7 by ring,
    neg_mul,Real.cos_neg] at hh
  linarith only [hh]

theorem sun_angle {c r s : ℝ} (hw : (c:ℂ)+ray s*r∈Hepta.frame 7 1)
    (hc : c<1) (hr : 1-c≤r) (hs : |s|<2/7) : s=0 ∧ r=1-c := by
  have hp : 0<Real.cos (1/7*pi) := by linarith [flat.1]
  have hh : r*Real.cos ((|s|-1/7)*pi)≤(1-c)*Real.cos (1/7*pi) := by
    rcases le_total 0 s with ht|ht
    · rw [abs_of_nonneg ht]; exact sun_project hw
    rw [abs_of_nonpos ht]
    apply sun_project
    rw [ray_neg]
    simpa only [map_add,map_mul,conj_ofReal] using Mirror.Hub.in_flip hw
  have hu := cosine_radius (s:=|s|-1/7) (b:=1/7)
    (abs_le.mpr ⟨by linarith [abs_nonneg s],by linarith⟩) (by norm_num)
  have hm : r=1-c := le_antisymm (le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_left hu (by linarith : 0≤r)).trans hh) hp) hr
  refine ⟨?_,hm⟩
  by_contra hn
  have ht : Real.cos (1/7*pi)<Real.cos ((|s|-1/7)*pi) := by
    rw [← Real.cos_abs ((|s|-1/7)*pi)]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    rw [abs_mul,abs_of_pos Real.pi_pos]
    exact mul_lt_mul_of_pos_right (abs_lt.mpr ⟨by linarith [abs_pos.mpr hn],by linarith⟩) Real.pi_pos
  rw [← hm] at hh
  exact hh.not_gt (mul_lt_mul_of_pos_left ht (by linarith))

end Hepta.Mix

