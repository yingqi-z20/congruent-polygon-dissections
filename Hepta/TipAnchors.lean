module
public import Hepta.TipSeedProof
public import Hepta.TipMarkTable
public import Hepta.SunReduced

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

def start_at (G : Goal) (hb : Satisfies ⟨x,y,0⟩ G.rows) : Tip.Start G where
  v := ⟨x,y,0⟩
  D := a.peak hc v
  bounds := hb
  same := a.agrees_at hc v
  hole p ho n := by
    by_contra! hh
    have hf := abs_lt.mp hh.2
    let t := coord ⟨x,y,0⟩ p-n
    have he : tick t=M.bearing p := by
      rw [show t=coord ⟨x,y,0⟩ p-n by rfl,tick_sub,a.angle,tick_iff.mpr ⟨n,rfl⟩,div_one]
    apply (M.upper_seed hc v).2 t hf.1 hf.2 (sub_ne_zero.mpr hh.1)
    rw [he];exact ho

include a hc in
theorem refine_sixth (hy : y=5/6) (hx : x<1/21) : x<1/42 := by
  obtain ⟨u⟩ := Germ.exists_germ M.L (p:=1) (subset_convexHull ℝ _ (show (1:ℂ)^7=1^7 by rfl))
  have := a.xp
  rcases lt_trichotomy x (1/42) with h|h|h
  · exact h
  · have hb : Satisfies ⟨x,y,0⟩ seedB.rows := by
      simp [seedB,Satisfies,Row.ok,Row.eval]
      repeat' first | constructor | linarith
    exact False.elim (((a.start_at hc u _ hb).sound seedB_won).1 rfl)
  have hb : Satisfies ⟨x,y,0⟩ seedU.rows := by
    simp [seedU,Satisfies,Row.ok,Row.eval]
    repeat' first | constructor | linarith
  exact False.elim (((a.start_at hc u _ hb).sound seedU_won).1 rfl)

theorem f_marks (he : x=5*y-4) (hx : x<1/21) :
    ∀ p∈seedF.want, (a.peak hc v).q ⟨p,false⟩=1 := by
  have := a.xp
  have hb : Satisfies ⟨x,y,0⟩ seedF.rows := by
    simp [seedF,Satisfies,Row.ok,Row.eval]
    repeat' first | constructor | linarith
  exact ((a.start_at hc v _ hb).sound seedF_won).2

theorem s_marks (hy : y=5/6) (hx : x<1/42) :
    ∀ p∈seedS.want, (a.peak hc v).q ⟨p,false⟩=1 := by
  have := a.xp
  have hb : Satisfies ⟨x,y,0⟩ seedS.rows := by
    simp [seedS,Satisfies,Row.ok,Row.eval]
    repeat' first | constructor | linarith
  exact ((a.start_at hc v _ hb).sound seedS_won).2

theorem half_marks (hn : ¬M.E 64 0) (he : x+y=1/2) :
    (a.peak hc v).q ⟨⟨-1,0⟩,false⟩=1 ∧ (a.peak hc v).q ⟨⟨0,-2⟩,false⟩=1 := by
  obtain ⟨_,_,_,s,hs,_,_,hq⟩ := a.only_half hc v hn
  obtain ⟨k,hk⟩ := a.fits_peak hc v hn hs _ hq
  have ht := hs.offset k
  have hm : Sun.Fits ⟨x,y,s+k⟩ sunPin.first 0 := by
    simpa only [sunPin,Sun.Fits,coord,Int.cast_zero,sub_zero,sub_add_eq_sub_sub] using hk
  have hw : Satisfies ⟨x,y,s+k⟩ sunPin.rows := by
    simp [sunPin,Satisfies,Row.ok,Row.eval]
    constructor <;> linarith
  obtain ⟨t,tt,_,hu⟩ := (a.world hc v hn ht).conclude sunPin_solved hq hm
    ⟨a.xp,a.xy,a.bounded⟩ hw
  simp [sunPin] at tt
  subst t
  exact ⟨hq,hu ⟨⟨0,-2⟩,false⟩ (by simp)⟩

end Normal
end Hepta.Mirror.Hub

