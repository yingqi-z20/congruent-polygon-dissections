module
public import Hepta.MixTau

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

def cyclic (h : M.Steps x y) : Mix.Line x y :=
  let pred (t : ℝ) := (tick t)^M.h=1
  let U := M.track w g h 1
  have hr : tick y=M.b⁻¹ := by rw [← h.hb,tick_neg,inv_inv]
  have h₁ (t : ℝ) : pred (t-x)↔pred t := by
    simp only [pred,tick_sub,h.ha,div_pow,M.roots.1,div_one]
  have h₂ (t : ℝ) : pred (t+y)↔pred t := by
    simp only [pred,tick_add,hr,mul_pow,inv_pow,M.roots.2.1,inv_one,mul_one]
  have h₃ (t : ℝ) : pred (t+x)↔pred t := by
    simp only [pred,tick_add,h.ha,mul_pow,M.roots.1,mul_one]
  have h₄ (t : ℝ) : pred (t-y)↔pred t := by
    simp only [pred,tick_sub,hr,div_pow,inv_pow,M.roots.2.1,inv_one,div_one]
  { P := fun t => if pred t then U.P t else 0
    N := fun t => if pred t then U.N t else 0
    J := fun t => if pred t then U.J t else 0
    left := by intro t;by_cases ht : pred t <;> simp [h₁,h₂,ht,U.left]
    right := by intro t;by_cases ht : pred t <;> simp [h₃,h₄,ht,U.right]
    cap := by intro t;split;exact U.cap _;decide }

theorem cyclic_lone (h : M.Steps x y) (he : M.q w g 1 false=1)
    (hf : M.q w g M.bend true=0) : (M.cyclic w g h).Lone := by
  have hb : tick (x-y)=M.bend := by rw [sub_eq_add_neg,tick_add,h.ha,h.hb,bend]
  simp [Mix.Line.Lone,cyclic,track,tick_zero,he,hb,hf]

theorem rim (h : M.Steps x y) (hs : x+y<2/21) (he : M.q w g 1 false=1)
    (hf : M.q w g M.bend true=0) (ht : (M.t+(M.u:ℂ)*g p)^7=1) : False := by
  let J (d : Circle) := d^M.h=1 ∧ M.q w g d false=1
  have hp : (M.t+spin g M.u p)^7=1 := ht
  have hm : spin g M.u p≠0 := fun h₀ => M.no_tau h hs (by rwa [h₀,add_zero] at hp)
  have hn : Wheel.radial p M.t (spin g M.u)≠0 :=
    div_ne_zero hm (fun h₀ => by simp [h₀] at hp)
  obtain ⟨s,hl,hr,hv⟩ := sector (n:=M.h) J (fun _ hw => hw.1) hn
    (fun d hd => Wheel.radial_fit (M.at_top w g d hd.2) hp)
  let D := M.cyclic w g h
  have hs' (t) (ht : D.P t=1) : J (tick t) := by
    simp [D,cyclic,track] at ht
    split at ht
    · exact ⟨by assumption,ht⟩
    contradiction
  have hg : D.Void ((2-s)/7) (s/7) := by
    intro t hl' hr' ht hw
    rcases lt_or_gt_of_ne ht with hh|hh
    · have h₁ := hv (t+1) (by linarith) (by linarith)
        (by rw [tick_add,tick_one,mul_one];exact hs' _ hw)
      linarith
    have h₁ := hv t hh (by linarith) (hs' _ hw)
    linarith
  have := D.local_gap h.xp h.yp (M.cyclic_lone w g h he hf) hg (by linarith) (by linarith)
  linarith

end Hepta.Mirror.Hub

