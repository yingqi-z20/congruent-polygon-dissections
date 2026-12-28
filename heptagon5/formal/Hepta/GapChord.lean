module
public import Hepta.GapTick

@[expose] public section
noncomputable section
namespace Hepta.Gap
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42

def ray (t : ℝ) := cis (t*pi)

theorem phase (t : ℝ) : (tick t:ℂ)-1 = (2*Real.sin (t*pi):ℝ) * (ray t*I) := by
  have h : (Real.sin (t*pi) : ℂ) = (cis (t*pi) - cis (-(t*pi))) / (2*I) := by
    rw [ofReal_sin,Complex.sin,cis,cis,ofReal_neg,neg_mul]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [tc,show t*(2*pi)=t*pi+t*pi by ring,cis_add,ofReal_mul,ofReal_ofNat,h,ray]
  have he : cis (-(t*pi))*cis (t*pi)=1 := by rw [← cis_add,neg_add_cancel];simp [cis]
  field_simp
  linear_combination he

theorem unit_ray (t : ℝ) : ‖ray t‖=1 := cis_norm _

theorem inward {z : ℂ} {t : ℝ} (ht : 0<t) (hu : t<1)
    (hp : 1+((tick t:ℂ)-1)*z∈frame 7 1) :
    |(root 42^3).im| *‖I*z‖ ≤ -(ray t*(I*z)).re := by
  have hc : Compass (root 42) := ⟨root_primitive (by decide),isolating⟩
  have hs : 0<2*Real.sin (t*pi) := mul_pos two_pos
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_left Real.pi_pos hu))
  have h := hc.depth hp
  rw [phase,mul_assoc,mul_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
    norm_mul (ray _),unit_ray,one_mul,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at h
  apply le_of_mul_le_mul_left _ hs
  rwa [mul_left_comm _ |(root 42^3).im|,mul_neg]

theorem pair_norm (x y : ℝ) :
    ‖ray y+ray x‖^2=2+2*Real.cos ((y-x)*pi) := by
  rw [Complex.sq_norm,normSq_add,← Complex.sq_norm,← Complex.sq_norm,
    unit_ray,unit_ray,← inv_eq_conj (unit_ray x),← div_eq_mul_inv,ray,ray,← cis_sub,
    cis,exp_ofReal_mul_I_re,sub_mul]
  ring

theorem side_sin : 4*|(root 42^3).im|^2=2+2*Real.cos ((5/7)*pi) := by
  have he := sq_norm_sub_sq_re (root 42^3)
  rw [norm_pow,show ‖root 42‖=1 from cis_norm _,one_pow] at he
  have hh : (root 42^6).re=Real.cos (2*pi/7) := by
    rw [root_pow,cis,exp_ofReal_mul_I_re]
    congr 1
    norm_num [step]
    ring
  rw [show root 42^6=root 42^3*root 42^3 by rw [← pow_add],mul_re] at hh
  rw [sq_abs,show 5/7*pi=pi-2*pi/7 by ring,Real.cos_pi_sub]
  linarith

end Hepta.Gap

