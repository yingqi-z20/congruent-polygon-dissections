module
public import Hepta.TipReverse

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


def Safe (M : Hub) (t : ℝ) (v : Germ M.L (M.crest t)) :=
  ∀ d : Circle, d^M.h=1 → M.q v (M.L.f 0).symm d true=1 → M.foot t≠turnBack d (M.foot t)

theorem Pin.moving (a : M.Pin t) (hh : 9<M.h) (hd : d^M.h=1)
    (he : M.foot t=turnBack d (M.foot t))
    (hm : ∀ v : Germ M.L (M.crest t), M.q v (M.L.f 0).symm d true=1) : False := by
  apply a.no_return a hh hd
  suffices (d:ℂ)*(tick t:ℂ)*tick t=1 by rw [this,one_pow]
  apply same_cone M.L a.top (by simp only [norm_mul,Circle.norm_coe,one_mul])
  intro v
  have hv : v.piece (sample (M.L.f 0).symm d true) := by
    simpa [q,present] using hm v
  filter_upwards [hv] with z hz
  rw [sample_apply] at hz
  have hf := a.inverted (d:=d) (z:=(M.L.f 0).symm z) hz
  rw [M.back_zero (p:=M.crest t),M.foot_back,← he,add_sub_cancel_left] at hf
  convert hf using 1
  rw [crest]
  field_simp

theorem Pin.choose (a : M.Pin t) (hh : 9<M.h) (ht : M.t^7≠1) :
    ∃ v, M.Safe t v := by
  by_contra! hn
  have hd (v : Germ M.L (M.crest t)) :
      ∃ d : Circle, d^M.h=1 ∧ M.q v (M.L.f 0).symm d true=1 ∧ M.foot t=turnBack d (M.foot t) := by
    have he := hn v
    unfold Safe at he
    push Not at he
    exact he
  obtain ⟨w⟩ := Germ.exists_germ M.L (subset_convexHull ℝ _ (a.top.trans (one_pow _).symm))
  obtain ⟨d,hd',_,he⟩ := hd w
  apply a.moving hh hd' he
  intro v
  obtain ⟨e,_,hq,hf⟩ := hd v
  have hm : d=e := by
    apply Circle.coe_injective
    apply mul_right_cancel₀ (M.foot_ne ht a.top)
    exact (starRingEnd ℂ).injective (he.symm.trans hf)
  rwa [hm]

theorem Safe.holds {v : Germ M.L (M.crest t)} (hv : M.q v (M.L.f 0).symm d true=1) :
    turnBack d (M.foot t)∈M.L.P := by
  have he := M.carries v (M.L.f 0).symm d true (by omega)
  rw [M.foot_back] at he
  exact he

theorem Safe.separate (a : M.Pin t) (b : M.Pin r) (hh : 9<M.h)
    {v : Germ M.L (M.crest t)} {w : Germ M.L (M.crest r)}
    (h : M.Safe t v) (hd : d^M.h=1)
    (hv : M.q v (M.L.f 0).symm d true=1) (hw : M.q w (M.L.f 0).symm d true=1) :
    ((d:ℂ)*(tick t:ℂ)*(tick r:ℂ)).re≤(Mix.ρ^6).re := by
  have hz : turnBack d (M.foot r)≠M.foot t := by
    intro he
    have hf := a.coincide b hh hd he.symm
    exact h d hd hv (by rw [hf,he,hf])
  have h₀ := M.at_corner a.top (Safe.holds hw)
  have h₁ := b.inverted (Safe.holds hv)
  apply arc_bound (by simp only [norm_mul,Circle.norm_coe,mul_one])
    (div_ne_zero (sub_ne_zero.mpr hz) (Circle.coe_ne_zero _)) h₀
  convert h₁ using 1
  field_simp
  ring

end Hepta.Mirror.Hub

