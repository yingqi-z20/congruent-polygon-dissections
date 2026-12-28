module
public import Hepta.TipReach

@[expose] public section
noncomputable section
namespace Hepta.Mix
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap


theorem ends_bound {z w : ℂ} (hz : ‖z‖<1) (hw : ‖w‖<1)
    (he : w-z=ray (2/7)-conj (ray (2/7))) : z.re<63/100 ∧ z.im< -(56/100) := by
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp only [sub_re,conj_re,sub_self] at hr
  simp only [sub_im,conj_im,ray_imag] at hi
  have hs : 78/100<Real.sin (2/7*pi) := by linarith [rimSin.1]
  have h₁ := (im_le_norm _).trans_lt hw
  refine ⟨?_,by linarith⟩
  have test {a : ℂ} (ha : ‖a‖<1) (hb : 78/100≤|a.im|) : a.re<63/100 := by
    have he := sq_norm_sub_sq_re a
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤78/100) hb 2
    rw [sq_abs] at ht
    have hm := pow_le_pow_left₀ (norm_nonneg a) ha.le 2
    nlinarith
  by_cases ha : 78/100≤w.im
  · rw [← sub_eq_zero.mp hr]
    exact test hw (ha.trans (le_abs_self _))
  exact test hz (by linarith [neg_le_abs z.im])

theorem ends_im {z : ℂ} (hz : z.re<63/100) (hw : z.im< -(56/100)) {l : ℝ}
    (hl : 0<l) (hu : l<1/14) : (ray (l+1/7)*z).im<0 := by
  have h₁ : 78/100<(ray (l+1/7)).re := by
    rw [ray_real]
    exact lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) reach112.1)
      (cosine_radius (by rw [abs_le];constructor <;> linarith) (by norm_num))
  have h₂ : 0≤(ray (l+1/7)).im := by
    rw [ray_imag]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (mul_le_of_le_one_left Real.pi_pos.le (by linarith))
  have h₃ : (ray (l+1/7)).im<63/100 := by
    have hs := sq_norm_sub_sq_re (ray (l+1/7))
    rw [unit_ray] at hs
    nlinarith
  rw [mul_im]
  have ht := mul_le_mul_of_nonneg_left hz.le h₂
  have he := mul_lt_mul_of_neg_right h₁ (show z.im<0 by linarith)
  linarith

theorem ends_ban {z w : ℂ} (hz : ‖z‖<1) (hw : ‖w‖<1)
    (he : w-z=ray (2/7)-conj (ray (2/7))) {l : ℝ} (hl : 0<l) (hu : l<1/14) :
    1+((tick l:ℂ)-1)*(ray (2/7)*z)∉Hepta.frame 7 1 := by
  intro hp
  obtain ⟨hr,hi⟩ := ends_bound hz hw he
  have ht := ends_im hr hi hl hu
  have hs := h.wings hp |>.2
  have h₁ : conj (ρ^3)*(((tick l:ℂ)-1)*(ray (2/7)*z))=
      (2*Real.sin (l*pi):ℝ)*(I*(ray (l+1/7)*z)) := by
    have hm : conj (ρ^3)*ray l*ray (2/7)=ray (l+1/7) := by
      rw [rho_ray,← ray_neg,← ray_add,← ray_add]
      congr 1;push_cast;ring
    rw [phase,← hm];ring
  rw [h₁,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,mul_re I,I_re,I_im,zero_mul,one_mul,zero_sub] at hs
  have hf : 0<2*Real.sin (l*pi) := mul_pos two_pos (sin_turn hl (by linarith))
  exact (mul_pos hf (neg_pos.mpr ht)).not_ge hs

end Hepta.Mix

