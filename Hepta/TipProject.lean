module
public import Hepta.TipSpan

@[expose] public section
noncomputable section
namespace Hepta.Mix
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap


theorem strict_proj {u z : ℂ} (hu : ‖u‖=1) (hv : (ρ^3).re<u.re)
    (hz : z≠0) (ha : 1+z∈Hepta.frame 7 1) : (u*z).re<0 := by
  have hr : z.re<0 := by
    linarith only [h.depth ha,mul_pos h.sine (norm_pos_iff.mpr hz)]
  have hi : |u.im|≤|(ρ^3).im| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,sq_abs]
    have hl := sq_norm_sub_sq_re u
    have ht := sq_norm_sub_sq_re (ρ^3)
    rw [hu] at hl;rw [h.un] at ht
    linarith only [hl,ht,pow_le_pow_left₀ h.halfbounds.1.le hv.le 2]
  obtain ⟨hw,he⟩ := h.wings ha
  rw [mul_re] at hw ⊢
  rw [mul_re,conj_re,conj_im] at he
  have hy : -(u.im*z.im)≤|((ρ^3).im*z.im)| := by
    apply (neg_le_abs _).trans
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
  rcases le_total 0 ((ρ^3).im*z.im) with hs|hs
  · rw [abs_of_nonneg hs] at hy
    linarith only [hy,hw,he,mul_lt_mul_of_neg_right hv hr]
  rw [abs_of_nonpos hs] at hy
  linarith only [hy,he,hw,mul_lt_mul_of_neg_right hv hr]

theorem one_side {t : ℝ} (ht : Tip.within t) :
    (ρ^3).re≤(conj (ρ^3)*(tick t:ℂ)).re := by
  rw [rho_ray,ray_tick,← ray_neg,← ray_add,ray_real,ray_real]
  apply cosine_radius _ (by norm_num)
  rw [abs_le]
  norm_num
  rcases ht with ⟨ha,hb⟩
  constructor <;> linarith

theorem one_side_lt {t : ℝ} (ht : Tip.within t) (hn : (tick t:ℂ)^7≠1) :
    (ρ^3).re<(conj (ρ^3)*(tick t:ℂ)).re := by
  have hl : 0<t := ht.1.lt_of_ne fun h => hn (by rw [← h,tick_zero,Circle.coe_one,one_pow])
  have hu : t<1/7 := ht.2.lt_of_ne fun h => hn (by
    rw [← Circle.coe_pow,← tick_nat,h,show (↑(7:ℕ):ℝ)*(1/7)=1 by norm_num,tick_one,Circle.coe_one])
  rw [rho_ray,ray_tick,← ray_neg,← ray_add,ray_real,ray_real,
    ← Real.cos_abs ((-(((3:ℕ):ℝ)/21)+2*t)*pi)]
  apply Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by norm_num;linarith [Real.pi_pos])
  rw [abs_mul,abs_of_pos Real.pi_pos]
  apply mul_lt_mul_of_pos_right _ Real.pi_pos
  rw [abs_lt]
  norm_num
  constructor <;> linarith

end Hepta.Mix

