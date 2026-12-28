module
public import Hepta.MixCases
public import Hepta.DialEval

@[expose] public section
noncomputable section
namespace Hepta.Mix
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap


theorem ray_add (x y : ℝ) : ray (x+y)=ray x*ray y := by rw [ray,add_mul,cis_add];rfl
theorem ray_sub (x y : ℝ) : ray (x-y)=ray x/ray y := by rw [ray,sub_mul,cis_sub];rfl
theorem ray_neg (x : ℝ) : ray (-x)=conj (ray x) := by
  rw [← inv_eq_conj (unit_ray x),← zero_sub x,ray_sub]
  simp [ray,cis]
theorem ray_real (x : ℝ) : (ray x).re=Real.cos (x*pi) := by rw [ray,cis,exp_ofReal_mul_I_re]
theorem ray_imag (x : ℝ) : (ray x).im=Real.sin (x*pi) := by rw [ray,cis,exp_ofReal_mul_I_im]
theorem ray_one : ray 1= -1 := by simp [ray,cis]
theorem ray_two : ray 2=1 := by rw [show (2:ℝ)=1+1 by norm_num,ray_add,ray_one];simp
theorem ray_tick (x : ℝ) : (tick x:ℂ)=ray (2*x) := by
  rw [tc,ray];congr 1;ring

theorem rho_ray (j : ℕ) : ρ^j=ray (j/21) := by
  rw [ρ,root_pow,ray]
  congr 1
  norm_num [step]
  ring

theorem apothem : (ρ^3).re=Real.cos (1/7*pi) := by rw [rho_ray,ray_real];norm_num

theorem tip_ray : tip=ray (6/7) := by
  rw [tip,rho_ray]
  congr 1
  norm_num

theorem tip_side : ρ^27*tip=ρ^3 := by
  rw [rho_ray,tip_ray,← ray_add,rho_ray,show (27:ℕ)/ (21:ℝ)+6/7=2+(3:ℕ)/(21:ℝ) by norm_num,
    ray_add,ray_two,one_mul]

theorem tip_im (z t : ℝ) :
    (ρ^27*(tip+z)*ray (-t)).im =
    Real.sin ((1/7-t)*pi)-z*Real.sin ((2/7-t)*pi) := by
  rw [mul_add,tip_side,add_mul,add_im,mul_comm (ρ^27),mul_assoc,mul_im (z:ℂ),
    ofReal_re,ofReal_im,zero_mul,add_zero,rho_ray,rho_ray,← ray_add,← ray_add,
    show (3:ℕ)/(21:ℝ)+ -t=1/7-t by push_cast;ring,
    show (27:ℕ)/(21:ℝ)+ -t=1+(2/7-t) by push_cast;ring,ray_add 1,ray_one,neg_one_mul,
    neg_im,ray_imag,ray_imag]
  ring

theorem back_sine {z t : ℝ} (ht : 0<t) (hs : t<1)
    (hq : -(z:ℂ)+(tick (-t):ℂ)*(tip+z)∈Hepta.frame 7 1) :
    Real.sin ((1/7-t)*pi)≤z*Real.sin ((2/7-t)*pi) := by
  have hq' : tip+((tick (-t):ℂ)-1)*(tip+z)∈Hepta.frame 7 1 := by
    convert hq using 1
    ring
  have he : (ρ^27*(tip+((tick (-t):ℂ)-1)*(tip+z))).re≤(ρ^3).re := h.cap hq' 4
  have hh : ρ^27*(((tick (-t):ℂ)-1)*(tip+z)) =
      (2*Real.sin (t*pi):ℝ)*(ρ^27*(tip+z)*ray (-t))*(-I) := by
    rw [phase,neg_mul,Real.sin_neg]
    push_cast
    ring
  have hm := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0<t*pi) (mul_lt_of_lt_one_left Real.pi_pos hs)
  rw [mul_add,tip_side,add_re,hh,mul_neg,neg_re,mul_I_re,neg_neg,mul_im,ofReal_re,ofReal_im,
      zero_mul,add_zero,tip_im] at he
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith only [he])
    (by positivity : 0<2*Real.sin (t*pi)))

end Hepta.Mix

