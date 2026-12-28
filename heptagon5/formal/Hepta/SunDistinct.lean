module
public import Hepta.SunEnds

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


theorem back_zero (M : Hub) {p : ℂ} (z : ℂ) :
    (M.L.f 0).symm z=(M.L.f 0).symm p+(z-p)/(M.u:ℂ) := by
  apply (M.L.f 0).injective
  have he := (M.L.f 0).apply_symm_apply p
  rw [M.single] at he
  rw [IsometryEquiv.apply_symm_apply,M.single,mul_add,mul_div_cancel₀ _ (Circle.coe_ne_zero _),
    ← add_assoc,he,add_sub_cancel]

namespace Sole
variable (a : M.Sole p)
include a

theorem held (hp : p^7=1) : (M.L.f 0).symm p∈M.L.P := by
  obtain ⟨v⟩ := Germ.exists_germ M.L (subset_convexHull ℝ _ (hp.trans (one_pow _).symm))
  simpa only [swapConj_false,Circle.coe_one,one_mul] using
    M.carries v (M.L.f 0).symm 1 false (by rw [a v];decide)

theorem distinct (hp : p^7=1) (hh : 9<M.h) (hn : ¬M.E 64 0) {d : Circle} (hd : d^M.h=1) :
    (M.L.f 0).symm p≠(d:ℂ)*((1-M.c:ℝ):ℂ) := by
  intro he
  have hu := Circle.coe_ne_zero M.u
  have h₁ := Circle.coe_ne_zero d
  have hp₀ := norm_ne_zero_iff.mp ((unit7 hp).trans_ne one_ne_zero)
  have hm : (M.u:ℂ)/(d⁻¹:Circle)=p := by
    have ht : ((d⁻¹:Circle):ℂ)/(M.u:ℂ)*p=1 := by
      apply same_cone M.L hp (by rw [norm_mul,norm_div,Circle.norm_coe,Circle.norm_coe,unit7 hp];norm_num)
      intro v
      filter_upwards [M.at_occ v (M.L.f 0).symm _ (M.on_rim v _ hn d he (a v))] with z hz
      rw [M.back_zero (p:=p),he,Circle.coe_inv] at hz
      rw [Circle.coe_inv]
      convert hz using 1
      push_cast
      field_simp
      ring
    field_simp at ht ⊢
    exact ht.symm
  exact M.ratio_seven hh (show (d⁻¹)^M.h=1 by rw [inv_pow,hd,inv_one]) (by rw [hm,hp])

end Sole
end Hepta.Mirror.Hub

