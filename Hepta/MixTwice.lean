module
public import Hepta.MixPairEnd

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}


def reflectU (d : Circle) := M.u^2 / d
def reversed (d : Circle) (z : ℂ) := M.t+(M.reflectU d:ℂ)*conj (z-M.t)

theorem reversed_eq (d : Circle) (z : ℂ) :
    M.reversed d (M.L.f 0 z)=M.L.f 0 (conj (d*z)) := by
  rw [reversed,reflectU,M.single,M.single,Circle.coe_div,Circle.coe_pow,
    add_sub_cancel_left,map_mul,map_mul,← inv_eq_conj (Circle.norm_coe d),
    ← inv_eq_conj (Circle.norm_coe M.u)]
  have := Circle.coe_ne_zero M.u
  have := Circle.coe_ne_zero d
  field_simp

theorem double_rule (hh : 9<M.h) {A B : ℂ} (ha : A^7=1) (hb : B^7=1) (hne : A≠B)
    (hx : M.reversed M.bend B ∈ Hepta.frame 7 1)
    (hy : M.reversed M.bend A ∈ Hepta.frame 7 1) :
    ((M.reflectU M.bend:ℂ)/(A*B)).re≤(Mix.ρ^6).re := by
  let l : ℂ := M.reflectU M.bend
  have hl : ‖l‖=1 := Circle.norm_coe _
  have hn : l^7≠1 := by
    intro he
    have hv : (M.u^2)^7=M.bend^7 := by
      change ((M.reflectU M.bend:ℂ))^7=1 at he
      rwa [← Circle.coe_pow,← Circle.coe_one,Circle.coe_inj,reflectU,div_pow,div_eq_one] at he
    have hd : M.bend^M.h=1 := by rw [bend,mul_pow,M.roots.1,M.roots.2.1,one_mul]
    apply M.remote hh
    rw [show 14=2*7 by rfl,pow_mul,pow_mul,hv,pow_right_comm,hd,one_pow]
  apply refl_gap ha hb hne hl _ hn (T:=M.t-l*conj M.t)
  · simpa only [reversed,map_sub,mul_sub,l,sub_add_eq_add_sub,add_sub_assoc] using hx
  · simpa only [reversed,map_sub,mul_sub,l,sub_add_eq_add_sub,add_sub_assoc] using hy
  rw [map_sub,map_mul,conj_conj,← inv_eq_conj hl,mul_sub,mul_inv_cancel_left₀
    (norm_ne_zero_iff.mp (hl.trans_ne one_ne_zero))]
  ring

variable {M} {m : ℕ} {δ d r q : ℝ}

theorem Pose.doubled (h : M.Pose m δ d r q)
    (hl : M.reversed M.bend (ray (δ-(m:ℝ)/7)) ∈ Hepta.frame 7 1)
    (hr : M.reversed M.bend (ray (δ+(m:ℝ)/7)) ∈ Hepta.frame 7 1) : 1/7 ≤ |q| := by
  have hx := h.chord.seven 0
  have hy := h.chord.seven m
  rw [show δ+(2*↑(0:ℕ)-m)/7=δ-(m:ℝ)/7 by push_cast;ring] at hx
  rw [show δ+(2*m-(m:ℝ))/7=δ+(m:ℝ)/7 by ring] at hy
  have hn : ray (δ-(m:ℝ)/7)≠ray (δ+(m:ℝ)/7) := by
    intro he
    have hv : 0<(m:ℝ)/7 ∧ (m:ℝ)/7<1 := by rcases h.chord.size with h|h <;> rw [h] <;> norm_num
    apply tick_unit hv.1 hv.2
    apply Circle.ext
    rw [ray_tick,Circle.coe_one,show 2*((m:ℝ)/7)=δ+m/7-(δ-m/7) by ring,ray_sub,he,
      div_self (norm_ne_zero_iff.mp ((unit_ray _).trans_ne one_ne_zero))]
  have he := M.double_rule h.high_order hx hy hn hr hl
  rw [reflectU,Circle.coe_div,Circle.coe_pow,bend,Circle.coe_mul,h.a,h.b,h.u,sq,←ray_add,←ray_add,
    ←ray_add,←ray_sub,←ray_sub,show (r+δ-q+(r+δ-q)-(r+d+(r-d))-(δ-m/7+(δ+m/7)))= -2*q by ring] at he
  have ht := angle_lower he
  rw [abs_mul,abs_neg,abs_of_pos two_pos] at ht
  linarith

end Hepta.Mirror.Hub

