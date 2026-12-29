module
public import Hepta.BowPlane

@[expose] public section
noncomputable section
namespace Hepta.Bow
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix


theorem angle_error (x y : ℝ) : ‖ray x-ray y‖≤|x-y| *pi := by
  have hs := Real.abs_sin_le_abs (x:=(x-y)/2*pi)
  have ht : ray x-ray y=((tick ((x-y)/2):ℂ)-1)*ray y := by
    rw [ray_tick,show 2*((x-y)/2)=x-y by ring,sub_one_mul,← ray_add,sub_add_cancel]
  rw [ht,Gap.phase,norm_mul,unit_ray,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    norm_mul,unit_ray,norm_I,one_mul,mul_one,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [abs_mul,abs_of_pos Real.pi_pos,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
  linarith only [hs]

theorem cap_ok (k : Kind) : k.limit*10000000≤(k.cap:ℝ) := by
  unfold Kind.limit Kind.cap
  split
  · norm_num
  push_cast
  linarith [Mix.flat.2]

theorem cos_error (i : ℤ) :
    |Real.cos (argAt i*pi)*10000000-Dial.cos i|≤2 := by
  rw [argAt,div_mul_eq_mul_div]
  exact Dial.cos_ok _

theorem sin_error (i : ℤ) :
    |Real.sin (argAt i*pi)*10000000-Dial.sin i|≤2 := by
  rw [argAt,div_mul_eq_mul_div]
  exact Dial.sin_ok _

theorem dot_error {x : ℝ} (hx : |x|≤3) {a b : ℝ} (h : |a*10000000-b|≤2) :
    -(6:ℝ)≤b*x-10000000*a*x ∧ b*x-10000000*a*x≤6 := by
  apply abs_le.mp
  rw [show b*x-10000000*a*x= -(a*10000000-b)*x by ring,abs_mul,abs_neg]
  exact (mul_le_mul h hx (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem base_err (k : Kind) (n : ℤ) (u : Point) :
    (k.base n).val u≤10000000*k.bias n u+12 := by
  have hc := cos_error (fixed n)
  have hs := sin_error (fixed n)
  rw [loc] at hc hs
  have h₁ := dot_error u.rx hc
  have h₂ := dot_error u.iy hs
  have h₃ := dot_error (u.az.trans (by norm_num : (1:ℝ)≤3)) hc
  cases k <;> simp only [Kind.base,Kind.bias,Plane.zero,Plane.val,
    Int.cast_zero,Int.cast_neg,mul_re,ray_real,ray_imag] <;> linarith

theorem shift_err (k : Kind) (i : ℤ) (u : Point) :
    (k.shift i).val u≤10000000*(ray (argAt i)*k.move u).re+12 := by
  have hc := cos_error i
  have hs := sin_error i
  have h₁ := dot_error u.rx hc
  have h₂ := dot_error u.iy hs
  have h₃ := dot_error (u.az.trans (by norm_num : (1:ℝ)≤3)) hc
  cases k <;> simp only [Kind.shift,Kind.move,Plane.val,Int.cast_zero,Int.cast_neg,mul_re,
    ray_real,ray_imag,neg_re,neg_im,conj_re,conj_im,ofReal_re,ofReal_im] <;> linarith

end Hepta.Bow

