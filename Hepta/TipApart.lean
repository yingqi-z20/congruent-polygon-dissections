module
public import Hepta.TipPin

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr
variable {M : Hub} {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}
open Mix.Play


variable {t u : ℝ}

def offset (M : Hub) := (M.u:ℂ)*((1-M.c:ℝ):ℂ)/M.t

theorem offset_live (ht : M.t^7=1) : M.offset≠0 := by
  have hp : M.t≠0 := by intro e;simp [e] at ht
  have hz : 1-M.c≠0 := sub_ne_zero.mpr M.not_one.symm
  exact div_ne_zero (mul_ne_zero (Circle.coe_ne_zero _) (ofReal_ne_zero.mpr hz)) hp

theorem Radial.corner (h : M.Radial t) (ht : M.t^7=1) :
    1+M.offset*(tick t:ℂ)∈Hepta.frame 7 1 := by
  have hp : M.t≠0 := by intro e;simp [e] at ht
  apply (spin_frame ht).mp
  convert M.along 0 h using 1
  rw [M.single,offset]
  field_simp

theorem Radial.negative (h : M.Radial t) (ht : M.t^7=1) : (M.offset*(tick t:ℂ)).re<0 := by
  have he := Mix.h.depth (h.corner ht)
  have hz := mul_pos Mix.h.sine (norm_pos_iff.mpr
    (mul_ne_zero (offset_live ht) (Circle.coe_ne_zero (tick t))))
  linarith

theorem Radial.two (h : M.Radial t) (k : M.Radial u) (hl : 5/14<u-t) (hu : u-t<9/14) :
    M.t^7≠1 := by
  intro ht
  have hn := near_one (t:=u-t-1/2) (by linarith) (by linarith)
  have hh : (tick (1/2):ℂ)= -1 := by rw [ray_tick,show (2:ℝ)*(1/2)=1 by norm_num,ray_one]
  apply hn.not_ge
  apply arc_bound (Circle.norm_coe _) (mul_ne_zero (offset_live ht) (Circle.coe_ne_zero _)) (h.corner ht)
  convert k.corner ht using 1
  rw [tick_sub,tick_sub,Circle.coe_div,Circle.coe_div,hh]
  field_simp
  ring

theorem tick_sym (t : ℝ) : (tick t:ℂ)+(tick (-t):ℂ)=(2*Real.cos (2*t*pi):ℝ) := by
  rw [tick_neg,Circle.coe_inv,inv_eq_conj (Circle.norm_coe _),ray_tick]
  apply Complex.ext <;> simp only [add_re,add_im,conj_re,conj_im,ray_real,ofReal_re,ofReal_im,
    add_neg_cancel,two_mul]

theorem Radial.four (h₁ : M.Radial (1/6)) (h₂ : M.Radial (-(1/6)))
    (h₃ : M.Radial (1/2+t)) (h₄ : M.Radial (1/2-t))
    (hl : -(1/7)<t) (hu : t<1/7) : M.t^7≠1 := by
  intro ht
  have hm : ((tick (1/6):ℂ)+(tick (-(1/6)):ℂ))=1 := by
    rw [tick_sym,show (2:ℝ)*(1/6)*pi=pi/3 by ring,Real.cos_pi_div_three]
    norm_num
  have hz : M.offset.re<0 := by
    have he := add_neg (h₁.negative ht) (h₂.negative ht)
    rwa [← add_re,← mul_add,hm,mul_one] at he
  have hn : 0<2*Real.cos (2*t*pi) := by
    have he := near_one hl hu
    rw [ray_tick,ray_real,cos_turn,show 2*pi/7=2/7*pi by ring] at he
    linarith [rimCos.1]
  have hh : (tick (1/2):ℂ)= -1 := by rw [ray_tick,show (2:ℝ)*(1/2)=1 by norm_num,ray_one]
  have he := add_neg (h₃.negative ht) (h₄.negative ht)
  rw [← add_re,← mul_add,sub_eq_add_neg (1/2:ℝ),tick_add,tick_add,Circle.coe_mul,Circle.coe_mul,
    ← mul_add,hh,neg_one_mul,tick_sym,mul_neg,neg_re,mul_re,ofReal_im,ofReal_re,mul_zero] at he
  linarith only [he,mul_neg_of_neg_of_pos hz hn]

theorem foot_ne (M : Hub) (ht : M.t^7≠1) {t : ℝ} (hs : (M.crest t)^7=1) : M.foot t≠0 := by
  intro he
  rw [← M.foot_image,he,M.single,mul_zero,add_zero] at hs
  exact ht hs

end Hepta.Mirror.Hub

