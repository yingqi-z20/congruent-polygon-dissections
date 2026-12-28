module
public import Hepta.TipNonzero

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


variable {t r l : ℝ} {d : Circle}


theorem Normal.remote_h (a : M.Normal x y) : 9<M.h := by
  have := M.six a.mix;have := M.nine;omega

theorem Pin.no_return (a : M.Pin t) (b : M.Pin r) (hh : 9<M.h) (hd : d^M.h=1) :
    ((d:ℂ)*(tick t:ℂ)*(tick r:ℂ))^7≠1 := by
  have hu : ((M.u:ℂ)^2)^7=(d:ℂ)^7 → False := by
    intro he
    apply M.remote hh
    apply Circle.coe_injective
    rw [Circle.coe_pow,Circle.coe_one,pow_mul,show (14:ℕ)=2*7 by rfl,pow_mul,he,
      ← pow_mul,mul_comm 7 M.h,pow_mul,← Circle.coe_pow,hd,Circle.coe_one,one_pow]
  intro he
  apply hu
  rw [← mul_one (((M.u:ℂ)^2)^7),← he,← mul_pow,
    show (M.u:ℂ)^2*((d:ℂ)*(tick t:ℂ)*(tick r:ℂ))=d*M.crest t*M.crest r by unfold crest;ring,
    mul_pow,mul_pow,a.top,b.top,mul_one,mul_one]

def turnBack (d : Circle) (z : ℂ) := conj ((d:ℂ)*z)

theorem back_twice (d : Circle) (z : ℂ) : turnBack d (turnBack d z)=z := by
  unfold turnBack
  rw [map_mul,conj_conj,← inv_eq_conj (Circle.norm_coe d),inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]

theorem back_apply (d : Circle) (z : ℂ) : (d:ℂ)*turnBack d z=conj z := by
  unfold turnBack
  rw [map_mul,← inv_eq_conj (Circle.norm_coe d),mul_inv_cancel_left₀ (Circle.coe_ne_zero _)]

theorem Pin.inverted (a : M.Pin t) {z : ℂ} (hz : turnBack d z∈M.L.P) :
    1+(d:ℂ)*(tick t:ℂ)*(z-turnBack d (M.foot t))∈Hepta.frame 7 1 := by
  have he := in_flip (M.at_corner a.top hz)
  rw [map_add,map_one,map_div₀,map_sub,turnBack,conj_conj,← inv_eq_conj (Circle.norm_coe _),
    div_inv_eq_mul,← back_apply d (M.foot t)] at he
  convert he using 1;ring

theorem Pin.coincide (a : M.Pin t) (b : M.Pin r) (hh : 9<M.h) (hd : d^M.h=1)
    (he : M.foot t=turnBack d (M.foot r)) : M.foot t=M.foot r := by
  have hf : M.foot r=turnBack d (M.foot t) := by rw [he,back_twice]
  have hg := back_apply d (M.foot r)
  have hi := back_apply d (M.foot t)
  rw [← he] at hg
  rw [← hf] at hi
  simp only [foot,map_sub,← inv_eq_conj (Circle.norm_coe (tick r)),
    ← inv_eq_conj (Circle.norm_coe (tick t))] at hg hi
  have h₀ : (d:ℂ)*((tick t:ℂ)-tick r)=(tick r:ℂ)⁻¹-(tick t:ℂ)⁻¹ := by
    linear_combination hg-hi
  have h₁ : ((d:ℂ)*(tick t:ℂ)*(tick r:ℂ)-1)*((tick t:ℂ)-tick r)=0 := by
    field_simp at h₀
    linear_combination h₀
  have hz : (d:ℂ)*(tick t:ℂ)*(tick r:ℂ)≠1 := by
    intro h;apply a.no_return b hh hd;rw [h,one_pow]
  have hc := sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left (sub_ne_zero.mpr hz))
  rw [foot,foot,hc]

end Hepta.Mirror.Hub

