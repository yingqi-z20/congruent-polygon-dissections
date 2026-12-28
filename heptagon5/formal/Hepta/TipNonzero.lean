module
public import Hepta.TipApart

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


open Sun
namespace Normal
variable (a : M.Normal x y) (hc : 0<M.c) (v : Germ M.L 1) {s : ℝ}

open Tip

include a hc

theorem nonzero_h (he : x+y=1/2) (hx : 1/7<x) (hu : x<1/6) (hn : ¬M.E 64 0) : M.t^7≠1 := by
  have h₁ : M.Radial (-x) := a.radial_at hc (n:=0)
    (fun v => (a.half_marks hc v hn he).1) (by simp [coord])
  have h₂ : M.Radial (2*x) := a.radial_at hc (n:= -1)
    (fun v => (a.half_marks hc v hn he).2) (by simp [coord];linarith)
  exact h₁.two h₂ (by linarith) (by linarith)

theorem nonzero_f (he : x=5*y-4) (hx : x<1/21) : M.t^7≠1 := by
  have := a.xp
  have h₁ : M.Radial (1-y) := a.radial_at hc (n:= -1) (q:=⟨0,-1⟩)
    (fun v => a.f_marks hc v he hx _ (by decide)) (by simp [coord];ring)
  have h₂ : M.Radial (7*y-5) := a.radial_at hc (n:=5) (q:=⟨0,7⟩)
    (fun v => a.f_marks hc v he hx _ (by decide)) (by simp [coord])
  exact h₁.two h₂ (by linarith) (by linarith)

theorem nonzero_s (hy : y=5/6) (hx : x<1/42) : M.t^7≠1 := by
  have := a.xp
  have h₁ : M.Radial (1/6) := a.radial_at hc (n:=4) (q:=⟨0,5⟩)
    (fun v => a.s_marks hc v hy hx _ (by decide)) (by simp [coord];linarith)
  have h₂ : M.Radial (-(1/6)) := a.radial_at hc (n:=1) (q:=⟨0,1⟩)
    (fun v => a.s_marks hc v hy hx _ (by decide)) (by simp [coord];linarith)
  have h₃ : M.Radial (1/2+2*x) := a.radial_at hc (n:=2) (q:=⟨2,3⟩)
    (fun v => a.s_marks hc v hy hx _ (by decide)) (by simp [coord];linarith)
  have h₄ : M.Radial (1/2-2*x) := a.radial_at hc (n:=2) (q:=⟨-2,3⟩)
    (fun v => a.s_marks hc v hy hx _ (by decide)) (by simp [coord];linarith)
  exact h₁.four h₂ h₃ h₄ (by linarith) (by linarith)

theorem nonzero : M.t^7≠1 := by
  rcases a.half_or_narrow hc with ⟨he,hx,hu,hn,_⟩|⟨hx,hy,he|he⟩
  · exact a.nonzero_h hc he hx hu hn
  · exact a.nonzero_f hc he hx
  exact a.nonzero_s hc he (a.refine_sixth hc he hx)

end Normal
end Hepta.Mirror.Hub

