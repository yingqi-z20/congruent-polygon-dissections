module
public import Hepta.TipContact

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate
open Gr Petal Gap Mix Q42 Mix.Play
open scoped Classical
open Filter hiding pi
open Real (pi)

variable {M : Hub} {x y t r l : ℝ} {d : Circle} {p : ℂ}

open Sun Tip
namespace Normal
variable (a : M.Normal x y) (hc : 0<M.c)


include a
theorem avoid_both (ht : (M.crest t)^7=1)
    (hl : ((M.u:ℂ)/M.a*conj (V 1)/M.crest t).re≤(Mix.ρ^6).re)
    (hr : ((M.u:ℂ)/M.b*V 1/M.crest t).re≤(Mix.ρ^6).re) : Avoids x y t := by
  have he : (tick (1/7):ℂ)=V 1 := by rw [ray_tick,v1];congr 1;ring
  have hn : (tick (-(1/7)):ℂ)=conj (V 1) := by
    rw [tick_neg,Circle.coe_inv,inv_eq_conj (Circle.norm_coe _),he]
  constructor
  · simpa only [sub_neg_eq_add] using
      avoid_ratio ht a.remote_h M.roots.1 (vertex_inv 1) hn a.ha hl
  exact avoid_ratio ht a.remote_h M.roots.2.1 (vertex_seven 1) he a.hb hr

theorem avoid_pin (hn : M.Neighbours) (h : M.Pin t) : Avoids x y t := by
  obtain ⟨⟨z,hz,hl⟩,⟨w,hw,hr⟩⟩ := hn
  apply a.avoid_both h.top
  · apply h.alone.other h.top a.remote_h M.roots.1 hz _ hl (vertex_inv 1)
    intro w hw;rw [← M.left]; exact M.along 2 hw
  apply h.alone.other h.top a.remote_h M.roots.2.1 hw _ hr (vertex_seven 1)
  intro w hw;rw [← M.right]; exact M.along 3 hw

theorem avoid_full (hf : M.Full (conj (V 1))) (ht : (M.crest t)^7=1)
    (hp : M.crest t∈M.L.part 0) : Avoids x y t := by
  apply a.avoid_both ht (M.left_norm a.remote_h (vertex_inv 1) ht hf hp)
  simpa only [conj_conj] using M.right_norm a.remote_h (vertex_inv 1) ht hf hp

theorem third_angle (hg : M.Guided (tick (-y))) (h : M.Pin t) (k : ℤ) :
    1/7 < |t+y-k| := by
  obtain ⟨v⟩ := Germ.exists_germ M.L (subset_convexHull ℝ _ (h.top.trans (one_pow _).symm))
  have ho := (M.forks v (M.L.f 0).symm 1 (h.alone v)).2.2
  rw [one_mul,← a.hb] at ho
  have hb : tick y^M.h=1 := by rw [a.hb,M.roots.2.1]
  have hi : tick (-y)^M.h=1 := by rw [tick_neg,inv_pow,hb,inv_one]
  by_contra! he
  obtain ⟨hl,hu⟩ := abs_le.mp he
  apply h.reach a.remote_h hb hi hg ho k 0
  simp only [Tip.within,Int.cast_zero]
  rcases le_total 0 (t+y-k) with hw|hw
  · left;repeat' first | constructor | linarith
  right;repeat' first | constructor | linarith

include hc
theorem anchor_y (hx : x<1/21) (he : x=5*y-4 ∨ y=5/6) : M.Guided (tick (-y)) := by
  rcases he with he|he
  · have hf := a.guided_at hc (q:=⟨0,-1⟩) (fun v => a.f_marks hc v he hx _ (by decide))
    simpa [coord] using hf
  have hs := a.guided_at hc (q:=⟨0,5⟩)
    (fun v => a.s_marks hc v he (a.refine_sixth hc he hx) _ (by decide))
  rw [show coord ⟨x,y,0⟩ ⟨0,5⟩= -y-(-5:ℤ) by simp [coord];linarith,minus_int] at hs
  exact hs

end Normal
end Hepta.Mirror.Hub

