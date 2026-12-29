module
public import Hepta.CornerNet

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

theorem edge_test {z : ℂ} {r : ℝ} (hr : 0<r)
    (he : 1+z*(r*(ρ^6-1)) ∈ frame 7 1) : 0 ≤ (ρ^3).im*z.im := by
  have ht := (h.wings he).2
  have h₁ : conj (ρ^3)*(ρ^6-1)=ρ^3-conj (ρ^3) := by
    rw [mul_sub,mul_one,show ρ^6=ρ^3*ρ^3 by rw [← pow_add],← mul_assoc,
      ← inv_eq_conj (h.un 3),inv_mul_cancel₀ (pow_ne_zero _ (h.prim.ne_zero (by decide))),one_mul]
  rw [show conj (ρ^3)*(z*(r*(ρ^6-1))) = r*z*(conj (ρ^3)*(ρ^6-1)) by ring,h₁] at ht
  simp only [mul_re,ofReal_re,mul_im,ofReal_im,sub_re,conj_re,sub_im,conj_im] at ht
  exact nonneg_of_mul_nonneg_right (by linarith only [ht]) hr

theorem shared_ray {x y : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) (hn : x≠y)
    {s t : ℝ} (hs : 0<s) (ht : 0<t)
    (hx' : 1+(y*conj x)*(s*(ρ^6-1)) ∈ frame 7 1)
    (hy' : 1+(x*conj y)*(t*(ρ^6-1)) ∈ frame 7 1) :
    2*|(ρ^3).im| ≤ ‖x-y‖ := by
  have ha := h.edge_test hs hx'
  have hb := h.edge_test ht hy'
  rw [show x*conj y=conj (y*conj x) by rw [map_mul,conj_conj,mul_comm],conj_im,mul_neg] at hb
  have hi : (y*conj x).im=0 :=
    (mul_eq_zero.mp (le_antisymm (neg_nonneg.mp hb) ha)).resolve_left (abs_pos.mp h.sine)
  have hxy : y*conj x ≠ 1 := by
    rw [← inv_eq_conj hx,← div_eq_mul_inv,Ne,div_eq_one_iff_eq
      (norm_ne_zero_iff.mp (by rw [hx];exact one_ne_zero))]
    exact hn.symm
  have he : y*conj x = -1 := by
    have hu := sq_norm_sub_sq_re (y*conj x)
    rw [norm_mul,norm_conj,hx,hy,hi] at hu
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (show (y*conj x).re^2=(1:ℝ)^2 by linarith) with h₁|h₁
    · exact (hxy (Complex.ext h₁ hi)).elim
    exact Complex.ext h₁ (by simp [hi])
  have hyx : y= -x := by
    rw [← inv_eq_conj hx,← div_eq_mul_inv,div_eq_iff
      (norm_ne_zero_iff.mp (by rw [hx];exact one_ne_zero)),neg_one_mul] at he
    exact he
  rw [hyx,sub_neg_eq_add,← two_mul,norm_mul,hx,mul_one]
  simpa using mul_le_mul_of_nonneg_left (abs_im_le_norm (ρ^3) |>.trans_eq (h.un _))
    (show (0:ℝ) ≤ 2 by norm_num)

end Compass
end Hepta.Q42

