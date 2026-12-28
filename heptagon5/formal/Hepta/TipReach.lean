module
public import Hepta.TipCap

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


theorem Pin.reach (a : M.Pin t) (hh : 9<M.h) {v : Germ M.L (M.crest t)}
    (hl : tick l ^ M.h=1) (hr : tick r ^ M.h=1) (hg : M.Guided (tick r))
    (hv : M.occ v (M.L.f 0).symm (tick l)=1) (k n : ℤ) :
    let A := l+t-k
    let B := l+r-n
    ¬ ((Tip.within A ∧ Tip.within B) ∨ (Tip.within (-A) ∧ Tip.within (-B))) := by
  intro A B he
  have ht : (tick A:ℂ)^7≠1 := by
    rw [show A=l+t-k by rfl,minus_int,tick_add,Circle.coe_mul,mul_comm]
    exact a.no_grid hh hl
  obtain ⟨e,he₁,he₂,he₃,he₄,he₅⟩ := permitted ht he
  let u : ℂ := (tick r:ℂ)*((1-M.c:ℝ):ℂ)
  have hu : u≠M.foot t := a.off_mark hh hr hg
  have hc := a.top
  have hs := strict_proj (u:=e*(tick A:ℂ)) (by rw [norm_mul,he₁,Circle.norm_coe,mul_one])
    he₄ (div_ne_zero (sub_ne_zero.mpr hu) (Circle.coe_ne_zero _)) (M.at_corner hc hg.held)
  have hf : e*tick A*((u-M.foot t)/(tick t:ℂ))=
      e*tick B*((1-M.c:ℝ):ℂ)-e*((tick l:ℂ)*M.foot t) := by
    unfold A B u
    rw [minus_int,minus_int,tick_add,tick_add,Circle.coe_mul,Circle.coe_mul]
    field_simp
  rw [hf,sub_re,mul_re (e*(tick B:ℂ)),ofReal_im,ofReal_re,mul_zero] at hs
  have hj := M.hit v (M.L.f 0).symm (tick l) (by omega)
  rw [M.foot_back] at hj
  have hq := he₃ _ hj
  rw [mul_add,add_re,mul_re e (M.c:ℂ),ofReal_re,ofReal_im,mul_zero,he₂] at hq
  have hp := sub_nonneg.mpr (M.center_in Mix.h).2.le
  linarith only [hs,hq,mul_le_mul_of_nonneg_right he₅ hp]

end Hepta.Mirror.Hub

