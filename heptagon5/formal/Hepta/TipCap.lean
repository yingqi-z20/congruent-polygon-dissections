module
public import Hepta.TipProject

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


theorem Pin.no_grid (h : M.Pin t) (hh : 9<M.h) (hd : d^M.h=1) :
    ((tick t:ℂ)*d)^7≠1 := by
  intro he
  apply M.ratio_seven hh hd
  rw [show (M.u:ℂ)/d=M.crest t/((tick t:ℂ)*d) by rw [crest];field_simp,div_pow,h.top,he,
    div_one]

theorem Pin.off_mark (h : M.Pin t) (hh : 9<M.h) (hd : d^M.h=1) (ha : M.Guided d) :
    (d:ℂ)*((1-M.c:ℝ):ℂ)≠M.foot t := by
  intro he
  have ht : (d:ℂ)/(tick t:ℂ)=1 := by
    apply same_cone M.L (p:=1) (one_pow _) (by rw [norm_div,Circle.norm_coe,Circle.norm_coe,div_one])
    intro v
    have hv : v.piece (sample M.atRoot d false) := by simpa [q,present] using ha v
    filter_upwards [hv] with z hz
    rw [sample_apply,swapConj_false,M.atRoot_apply] at hz
    convert M.at_corner h.top hz using 1
    rw [← he]
    push_cast;ring
  apply h.no_grid hh (show (d⁻¹)^M.h=1 by rw [inv_pow,hd,inv_one])
  rw [div_eq_iff (Circle.coe_ne_zero _),one_mul] at ht
  rw [Circle.coe_inv,← ht,mul_inv_cancel₀ (Circle.coe_ne_zero _),one_pow]

theorem permitted {a b : ℝ} (hb : (tick a:ℂ)^7≠1)
    (h : (Tip.within a ∧ Tip.within b) ∨ (Tip.within (-a) ∧ Tip.within (-b))) :
    ∃ e : ℂ, ‖e‖=1 ∧ e.re=(Mix.ρ^3).re ∧
      (∀ z∈Hepta.frame 7 1, (e*z).re≤e.re) ∧
      (Mix.ρ^3).re<(e*tick a).re ∧ (Mix.ρ^3).re≤(e*tick b).re := by
  rcases h with ⟨ha,hc⟩|⟨ha,hc⟩
  · refine ⟨conj (Mix.ρ^3),by rw [norm_conj,Mix.h.un],conj_re _,?_,one_side_lt ha hb,one_side hc⟩
    intro z hz
    have he : (Mix.ρ^39*z).re≤(Mix.ρ^3).re := Mix.h.cap hz 6
    rwa [Mix.h.reverse 39 3 rfl,← conj_re (Mix.ρ^3)] at he
  have he (u : ℝ) : (conj (Mix.ρ^3)*(tick (-u):ℂ)).re=(Mix.ρ^3*tick u).re := by
    rw [tick_neg,Circle.coe_inv,inv_eq_conj (Circle.norm_coe _),← map_mul,conj_re]
  have hx : (tick (-a):ℂ)^7≠1 := by
    rw [tick_neg,Circle.coe_inv,inv_pow,Ne,inv_eq_one];exact hb
  exact ⟨_,Mix.h.un 3,rfl,fun _ hz => Mix.h.cap hz 0,
    by rw [← he];exact one_side_lt ha hx,by rw [← he];exact one_side hc⟩

end Hepta.Mirror.Hub

