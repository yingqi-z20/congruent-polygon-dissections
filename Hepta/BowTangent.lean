module
public import Hepta.BowMarks

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub.Bar
open Complex Jet
open scoped ComplexConjugate

open Gr
variable {M : Hub} (B : M.Bar) {j k : ℕ}

open Petal
open scoped Classical
open Bow

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}


theorem apex {a : ℝ} (ha : ray a^7=1) {t u : ℂ}
    (hx : t+u*(ray a-t)∈Hepta.frame 7 1) (b : Bool) :
    (ray (((if b then 2 else -2:ℤ):ℝ)/14-a)*((u-1)*(ray a-t))).re≤0 := by
  have hr : conj (ray a)^7=1 := by rw [← map_pow,ha,map_one]
  have hc : conj (ray a)*ray a=1 := by
    rw [← inv_eq_conj (unit_ray _),inv_mul_cancel₀ (norm_ne_zero_iff.mp ((unit_ray _).trans_ne one_ne_zero))]
  have he : 1+conj (ray a)*((u-1)*(ray a-t))∈Hepta.frame 7 1 := by
    convert (spin_frame hr).mpr hx using 1
    linear_combination -hc
  have hw := Mix.h.wings he
  rw [rho_ray,show (↑(3:ℕ):ℝ)/21=1/7 by norm_num,← ray_neg (1/7)] at hw
  rw [sub_eq_add_neg,ray_add,ray_neg,mul_assoc]
  cases b
  · rw [show (↑(if false then 2 else -2:ℤ):ℝ)/14= -(1/7) by norm_num]
    exact hw.2
  rw [show (↑(if true then 2 else -2:ℤ):ℝ)/14=1/7 by norm_num]
  exact hw.1

theorem quarter : ray (1/2)=I := by
  rw [ray,cis,show (1:ℝ)/2*pi=pi/2 by ring,Complex.ofReal_div,Complex.ofReal_ofNat]
  exact Complex.exp_pi_div_two_mul_I

theorem counter {x a : ℝ} {z : ℂ} (hx : 0<x) (hu : x<1)
    (hh : (ray a*((ray (2*x)-1)*z)).re≤0) : (ray (a+(1/2+x))*z).re≤0 := by
  have hm : 0<2*Real.sin (x*pi) := mul_pos two_pos (sin_turn hx hu)
  rw [← ray_tick,Gap.phase,show ray a*((↑(2*Real.sin (x*pi):ℝ)*(ray x*I))*z)=
    (↑(2*Real.sin (x*pi):ℝ))*(ray (a+(1/2+x))*z) by rw [ray_add,ray_add,quarter];ring,
    mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at hh
  exact nonpos_of_mul_nonpos_right hh hm

theorem clock {x a : ℝ} {z : ℂ} (hx : x<0) (hu : -1<x)
    (hh : (ray a*((ray (2*x)-1)*z)).re≤0) : (ray (a+(-1/2+x))*z).re≤0 := by
  have hm : 0<2*Real.sin (-x*pi) := mul_pos two_pos (sin_turn (by linarith) (by linarith))
  rw [← ray_tick,Gap.phase,show ray a*((↑(2*Real.sin (x*pi):ℝ)*(ray x*I))*z)=
    (↑(2*Real.sin (-x*pi):ℝ))*(ray (a+(-1/2+x))*z) by
      rw [ray_add,ray_add,neg_div,ray_neg,quarter,conj_I,neg_mul,Real.sin_neg]
      push_cast
      ring,
    mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at hh
  exact nonpos_of_mul_nonpos_right hh hm


theorem slant (hs : B.special=false) (e : Bool) {i : ℕ} (hi : demands (B.choice e) i)
    (hl : i=2 ∨ i=3) (b : Bool) : (B.job.tangent e i b).holds B.angles B.pt := by
  obtain ⟨_,h₁,h₂,-⟩ := B.usual hs
  obtain ⟨h₃,h₄⟩ := abs_lt.mp h₂
  obtain ⟨_,w,hw,ha,-⟩ := B.ending e
  have ht := apex (B.rooted e) (B.moved e hi (by unfold Bow.rev;simp;omega)) b
  let s : ℤ := if b then 2 else -2
  let v := B.job.edge e
  refine ⟨displacement hw ha,?_⟩
  rcases hl with rfl|rfl
  · rw [show (Bow.arc 2).eval B.angles=2*((B.r+B.d)/2) by
        change lhs.eval B.angles=_
        simp [lhs,Form.eval,angles];ring] at ht
    have hh := counter (by linarith : 0<(B.r+B.d)/2) (by linarith) ht
    change 0+(ray ((Form.const (s-v)+(⟨7,1,1,0⟩:Form)).eval B.angles)*(ray (v/14)-M.t)).re≤0
    rw [zero_add,Form.eval_add,Form.eval_const,Int.cast_sub,sub_div,show
      (⟨7,1,1,0⟩:Form).eval B.angles=1/2+(B.r+B.d)/2 by simp [angles,Form.eval];ring]
    exact hh
  rw [show (Bow.arc 3).eval B.angles=2*((B.r-B.d)/2) by
        change rhs.eval B.angles=_
        simp [rhs,Form.eval,angles];ring] at ht
  have hh := clock (by linarith : (B.r-B.d)/2<0) (by linarith) ht
  change 0+(ray ((Form.const (s-v)+(⟨-7,-1,1,0⟩:Form)).eval B.angles)*(ray (v/14)-M.t)).re≤0
  rw [zero_add,Form.eval_add,Form.eval_const,Int.cast_sub,sub_div,show
    (⟨-7,-1,1,0⟩:Form).eval B.angles= -1/2+(B.r-B.d)/2 by simp [angles,Form.eval];ring]
  exact hh

end Hepta.Mirror.Hub.Bar

