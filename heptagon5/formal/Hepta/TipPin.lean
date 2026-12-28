module
public import Hepta.TipAnchors
public import Hepta.TipSound
public import Hepta.TipTable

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


variable {t r : ℝ} {d : Circle}

def crest (M : Hub) (t : ℝ) := (M.u:ℂ)*(tick t:ℂ)
def foot (M : Hub) (t : ℝ) := (tick t:ℂ)-M.t/(M.u:ℂ)

structure Pin (M : Hub) (t : ℝ) : Prop where
  top : (M.crest t)^7=1
  alone : M.Sole (M.crest t)

theorem pin_iff (M : Hub) :
    M.Pin t ↔ ∃ p : ℂ, p^7=1 ∧ M.Sole p ∧ (tick t:ℂ)=p/(M.u:ℂ) := by
  constructor
  · intro h
    exact ⟨_,h.top,h.alone,by rw [crest,mul_div_cancel_left₀ _ (Circle.coe_ne_zero _)]⟩
  rintro ⟨p,hp,ha,he⟩
  have ht : M.crest t=p := by rw [crest,he,mul_div_cancel₀ _ (Circle.coe_ne_zero _)]
  exact ⟨by rwa [ht],by rwa [ht]⟩

theorem foot_image (M : Hub) (t : ℝ) : M.L.f 0 (M.foot t)=M.crest t := by
  rw [M.single,foot,crest,mul_sub,mul_div_cancel₀ _ (Circle.coe_ne_zero _),add_sub_cancel]

theorem foot_back (M : Hub) (t : ℝ) : (M.L.f 0).symm (M.crest t)=M.foot t := by
  rw [← M.foot_image,IsometryEquiv.symm_apply_apply]

theorem Pin.held (h : M.Pin t) : M.foot t∈M.L.P := by
  rw [← M.foot_back];exact h.alone.held h.top

theorem at_corner (M : Hub) {z : ℂ} (ht : (M.crest t)^7=1) (hz : z∈M.L.P) :
    1+(z-M.foot t)/(tick t:ℂ) ∈Hepta.frame 7 1 := by
  apply (spin_frame ht).mp
  convert M.along 0 hz using 1
  rw [M.single,crest,foot]
  field_simp
  ring

def Guided (M : Hub) (d : Circle) := ∀ v : Germ M.L 1, M.q v M.atRoot d false=1
def Radial (M : Hub) (t : ℝ) := (tick t:ℂ)*((1-M.c:ℝ):ℂ)∈M.L.P

theorem Guided.held (hh : M.Guided d) : (d:ℂ)*((1-M.c:ℝ):ℂ)∈M.L.P := by
  obtain ⟨v⟩ := Germ.exists_germ M.L (p:=1) (subset_convexHull ℝ _ (show (1:ℂ)^7=1^7 by rfl))
  simpa [M.atRoot_apply] using M.carries v M.atRoot d false (by rw [hh v];decide)

theorem Normal.guided_at (a : M.Normal x y) (hc : 0<M.c) {q : Site}
    (he : ∀ v : Germ M.L 1, (a.peak hc v).q ⟨q,false⟩=1) :
    M.Guided (tick (coord ⟨x,y,0⟩ q)) := by
  rw [a.angle];exact he

theorem Normal.radial_at (a : M.Normal x y) (hc : 0<M.c) {q : Site}
    (he : ∀ v : Germ M.L 1, (a.peak hc v).q ⟨q,false⟩=1)
    {n : ℤ} (hr : coord ⟨x,y,0⟩ q=t+n) : M.Radial t := by
  have hf := (a.guided_at hc he).held
  rwa [hr,tick_add,tick_iff.mpr ⟨n,rfl⟩,mul_one] at hf

end Hepta.Mirror.Hub

