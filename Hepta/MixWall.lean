module
public import Hepta.MixRadius

@[expose] public section
noncomputable section
namespace Hepta.Mix
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap


theorem project {s c r : ℝ} (h₁ : (c:ℂ)-ray s*r∈Hepta.frame 7 1)
    (j : ℕ) (v : ℝ) (hv : ρ^(6*j+3)= -ray v) :
    -c*Real.cos (v*pi)+r*Real.cos ((v+s)*pi)≤Real.cos (1/7*pi) := by
  have h₂ := h.cap h₁ j
  rw [hv,apothem,mul_sub,neg_mul,neg_mul,← mul_assoc,← ray_add,sub_re,neg_re,
    neg_re,mul_re,mul_re,ofReal_im,ofReal_im,ofReal_re,ofReal_re,ray_real,ray_real] at h₂
  linarith

theorem lower_wall {s c r : ℝ} (h₁ : (c:ℂ)-ray s*r∈Hepta.frame 7 1) :
    -c+r*Real.cos (s*pi)≤Real.cos (1/7*pi) := by
  have hh := project h₁ 3 0 (by
    rw [rho_ray,show (↑(6*3+3:ℕ):ℝ)/21=1+0 by norm_num,ray_add,ray_one,neg_one_mul])
  simpa using hh

theorem side_wall {s c r : ℝ} (h₁ : (c:ℂ)-ray s*r∈Hepta.frame 7 1) :
    -c*Real.cos (2/7*pi)+r*Real.cos ((|s|-2/7)*pi)≤Real.cos (1/7*pi) := by
  rcases le_total 0 s with hs|hs
  · have hh := project h₁ 2 (-(2/7)) (by
      rw [rho_ray,show (↑(6*2+3:ℕ):ℝ)/21=1+ -(2/7) by norm_num,ray_add,ray_one,neg_one_mul])
    rw [abs_of_nonneg hs,show s-2/7= -(2/7)+s by ring]
    rwa [neg_mul _ pi,Real.cos_neg] at hh
  have hh := project h₁ 4 (2/7) (by
    rw [rho_ray,show (↑(6*4+3:ℕ):ℝ)/21=1+2/7 by norm_num,ray_add,ray_one,neg_one_mul])
  rw [abs_of_nonpos hs,show -s-2/7= -(2/7+s) by ring,neg_mul _ pi,Real.cos_neg]
  exact hh

theorem cosine_radius {s b : ℝ} (hs : |s|≤b) (hb : b≤1) :
    Real.cos (b*pi)≤Real.cos (s*pi) := by
  rw [← Real.cos_abs (s*pi),abs_mul,abs_of_pos Real.pi_pos]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (mul_le_of_le_one_left Real.pi_pos.le hb) (mul_le_mul_of_nonneg_right hs Real.pi_pos.le)

theorem wall {s c r g z b : ℝ} (h₁ : (c:ℂ)-ray s*r∈Hepta.frame 7 1)
    (hc : z < -c) (hz : 28/100 ≤ z) (hr : Real.sin (2/7*pi)≤r)
    (hs : |s|≤g) (hf : 11/112≤b) (hg : g-2/7≤b) (hb : b≤1)
    (hv : 0≤Real.cos (b*pi)) (he : 901/1000<z*(623/1000)+781/1000*Real.cos (b*pi)) : False := by
  have hr' : 781/1000≤r := by linarith [rimSin.1]
  have hc' : Real.cos (1/7*pi)≤901/1000 := by linarith [flat.2]
  rcases le_total |s| (3/16) with ht|ht
  · have hh : 831/1000≤Real.cos (s*pi) := by
      linarith [cosine_radius ht (by norm_num),wallCos.1]
    have hu := mul_le_mul hr' hh (by norm_num) (by linarith)
    linarith only [lower_wall h₁,hu,hc,hz,hc']
  have hh := cosine_radius (s:=|s|-2/7) (abs_le.mpr ⟨by linarith,by linarith⟩) hb
  have hu := mul_le_mul hr' hh hv (by linarith)
  have ht' := mul_le_mul hc.le (show 623/1000≤Real.cos (2/7*pi) by linarith [rimCos.1])
    (by norm_num) (by linarith)
  linarith only [side_wall h₁,hu,he,ht',hc']

end Hepta.Mix

