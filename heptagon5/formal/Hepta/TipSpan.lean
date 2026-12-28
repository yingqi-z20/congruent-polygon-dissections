module
public import Hepta.TipChoice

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


theorem minus_int (t : ℝ) (k : ℤ) : tick (t-k)=tick t := by
  rw [tick_sub,tick_iff.mpr ⟨k,rfl⟩,div_one]

theorem Safe.mirror (a : M.Pin t) (b : M.Pin r) (hh : 9<M.h)
    {v : Germ M.L (M.crest t)} {w : Germ M.L (M.crest r)} (h : M.Safe t v)
    (hd : tick l ^ M.h=1)
    (hv : M.q v (M.L.f 0).symm (tick l) true=1)
    (hw : M.q w (M.L.f 0).symm (tick l) true=1) (n : ℤ) :
    1/7 < |l+t+r-n| := by
  apply outside_two
  · rw [minus_int,tick_add,tick_add,Circle.coe_mul,Circle.coe_mul]
    exact h.separate a b hh hd hv hw
  rw [minus_int,tick_add,tick_add,Circle.coe_mul,Circle.coe_mul]
  exact a.no_return b hh hd

theorem turn_member {v : Germ M.L (M.crest t)} (hv : M.q v (M.L.f 0).symm d false=1) :
    (d:ℂ)*M.foot t∈M.L.P := by
  have he := M.carries v (M.L.f 0).symm d false (by omega)
  rw [M.foot_back] at he;exact he

theorem Pin.chord (a : M.Pin t) {v : Germ M.L (M.crest t)}
    (hv : M.q v (M.L.f 0).symm d false=1) :
    1+((d:ℂ)-1)*(M.foot t/tick t)∈Hepta.frame 7 1 := by
  convert M.at_corner a.top (turn_member hv) using 1
  ring

theorem Pin.span (a : M.Pin t) (ht : M.t^7≠1) {v : Germ M.L (M.crest t)}
    (h₁ : M.q v (M.L.f 0).symm (tick l) false=1)
    (h₂ : M.q v (M.L.f 0).symm (tick r) false=1)
    (hl : 0<l) (hr : r<0) : 2/7≤l-r := by
  by_contra! hn
  have hp : M.q v (M.L.f 0).symm (tick (1+r)) false=1 := by rw [tick_add,tick_one,one_mul];exact h₂
  have he := short_cone (div_ne_zero (M.foot_ne ht a.top) (Circle.coe_ne_zero _))
    hl (by linarith) (show 0<1+r by linarith) (by linarith) (a.chord h₁) (a.chord hp)
  linarith

end Hepta.Mirror.Hub

