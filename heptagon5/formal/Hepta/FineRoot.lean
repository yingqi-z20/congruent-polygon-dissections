module
public import Hepta.CosTable

@[expose] public section
noncomputable section
namespace Hepta.Fine
open Complex
open scoped ComplexConjugate

open Q42

def ζ := root 1260
def ρ := root 42

theorem prim : IsPrimitiveRoot ζ 1260 := root_primitive (by decide)
theorem main : Compass ρ := ⟨root_primitive (by decide),isolating⟩
theorem un (k : ℕ) : ‖ζ^k‖=1 := by rw [norm_pow,prim.norm'_eq_one (by decide),one_pow]

theorem thirtieth : ζ^30=ρ := by
  rw [ζ,root_pow,ρ,root]
  congr 1
  norm_num [step]
  ring

def pol2 (x : ℝ) := x^2-2
def pol3 (x : ℝ) := x^3-3*x
def pol5 (x : ℝ) := x^5-5*x^3+5*x

theorem twice {z : ℂ} (h : ‖z‖=1) : 2*(z^2).re=pol2 (2*z.re) := by
  rw [pol2,pow_two z,mul_re]
  have ha := Complex.sq_norm z
  rw [normSq_apply,h] at ha
  linarith

theorem thrice {z : ℂ} (h : ‖z‖=1) : 2*(z^3).re=pol3 (2*z.re) := by
  have ha := Complex.sq_norm z
  rw [normSq_apply,h] at ha
  simp only [pol3,show z^3=z*z*z by ring,mul_re,mul_im]
  linear_combination 6*z.re*ha

theorem fifth {z : ℂ} (h : ‖z‖=1) : 2*(z^5).re=pol5 (2*z.re) := by
  have ha := Complex.sq_norm z
  rw [normSq_apply,h] at ha
  simp only [pol5,show z^5=z*z*z*z*z by ring,mul_re,mul_im]
  linear_combination -10*z.re*(z.im^2-3*z.re^2+1)*ha

theorem two_up {x y : ℝ} (h : 49/25 ≤ x) (h' : x≤y) : pol2 x ≤ pol2 y := by
  unfold pol2
  gcongr

theorem three_up {x y : ℝ} (h : 49/25 ≤ x) (h' : x≤y) : pol3 x ≤ pol3 y := by
  have hn := (by norm_num : (1:ℝ)≤49/25).trans h
  have hp : 0≤y^2+x*y+x^2-3 := by nlinarith
  unfold pol3
  linarith [mul_nonneg (sub_nonneg.mpr h') hp]

theorem five_up {x y : ℝ} (h : 49/25 ≤ x) (h' : x≤y) : pol5 x ≤ pol5 y := by
  have hs (u : ℝ) : pol5 u =
      (u-19/10)^5+19/2*(u-19/10)^4+311/10*(u-19/10)^3+
      4009/100*(u-19/10)^2+32021/2000*(u-19/10)-3401/100000 := by unfold pol5; ring
  rw [hs,hs]
  have hp : 0≤x-19/10 := by linarith
  gcongr

theorem near {k : ℕ} (hk : k≤30) : 49/25 ≤ 2*(ζ^k).re := by
  refine lower_base.trans ?_
  rw [ζ,root_pow,root,cis,cis,exp_ofReal_mul_I_re,exp_ofReal_mul_I_re]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · unfold step; positivity
  · norm_num [step]; linarith [Real.pi_pos]
  · have hk' : (k:ℝ)≤30 := by exact_mod_cast hk
    norm_num [step]
    linarith [mul_le_mul_of_nonneg_right hk' Real.pi_pos.le]

end Hepta.Fine
