module
public import Hepta.SunSupport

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


def Anchored (M : Hub) (d : Circle) := d=1 ∨ d=M.a⁻¹ ∨ d=M.b⁻¹

theorem Anchored.seat {d : Circle} (a : M.Anchored d) {z : ℂ} (hz : z∈M.L.P) :
    (M.c:ℂ)+((d⁻¹:Circle):ℂ)*z∈Hepta.frame 7 1 := by
  rcases a with rfl|rfl|rfl
  · simpa using M.central hz
  · rw [inv_inv,← M.left];exact M.along 2 hz
  rw [inv_inv,← M.right];exact M.along 3 hz

theorem Sole.direct {d : Circle} (a : M.Sole p) (hp : p^7=1) (hh : 9<M.h) (hn : ¬M.E 64 0)
    (hd : d^M.h=1) (hw : (d:ℂ)*((1-M.c:ℝ):ℂ)∈M.L.P) (hs : M.Anchored d) :
    ((M.u:ℂ)*d/p).re≤(Mix.ρ^6).re := by
  let w := (M.L.f 0).symm p
  have hd₀ := Circle.coe_ne_zero d
  have hp₀ := norm_ne_zero_iff.mp ((unit7 hp).trans_ne one_ne_zero)
  apply arc_bound (z:=w/(d:ℂ)-((1-M.c:ℝ):ℂ))
    (by rw [norm_div,norm_mul,Circle.norm_coe,Circle.norm_coe,unit7 hp];norm_num)
  · exact sub_ne_zero.mpr (fun e => a.distinct hp hh hn hd ((div_eq_iff hd₀).mp e |>.trans (mul_comm ..)))
  · convert hs.seat (a.held hp) using 1
    rw [Circle.coe_inv,div_eq_mul_inv]
    push_cast
    dsimp only [w]
    ring
  apply (spin_frame hp).mp
  have ht : M.t+(M.u:ℂ)*w=p := (M.single w).symm.trans ((M.L.f 0).apply_symm_apply p)
  convert M.along 0 hw using 1
  rw [M.single]
  field_simp
  linear_combination -ht

end Hepta.Mirror.Hub

