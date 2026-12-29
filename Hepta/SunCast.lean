module
public import Hepta.SunStrip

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


def peak : Play.Lamps := M.mixedOrbit v M.atRoot a.mix (M.upper_seed hc v).1

theorem tagged (q : Col) (h : Sun.close (pole q)) : M.Anchored (M.bearing (pole q)) := by
  rcases of_decide_eq_true h with e|e|e
  · left;rw [e];simp [bearing,Gap.origin]
  · right;left;rw [e];simp [bearing]
  right;right;rw [e];simp [bearing]

theorem incoming (q : Col) (hu : (a.peak hc v).q q=1) :
    (M.bearing (pole q):ℂ)*((1-M.c:ℝ):ℂ)∈M.L.P := by
  have ht := M.carries v M.atRoot (M.bearing q.pt) q.b
    (show 0<(a.peak hc v).q q by omega)
  rw [M.atRoot_apply] at ht
  rcases q with ⟨r,b⟩
  cases b
  · simpa [pole] using ht
  have he : M.bearing (pole ⟨r,true⟩)=(M.bearing r)⁻¹ := by simp [bearing,pole,mul_comm]
  rw [he,Circle.coe_inv,inv_eq_conj (Circle.norm_coe _)]
  simpa only [swapConj_true,map_mul,map_sub,map_one,conj_ofReal,ofReal_sub,ofReal_one] using ht

theorem agrees_at (p q : Site) (k : ℤ) (h : coord ⟨x,y,s⟩ (Sun.diff p q)=k) (b : Bool) (i : ℕ) :
    (a.peak hc v).q (supply p b i)=(a.peak hc v).q (supply q b i) := by
  have ht : M.bearing p=M.bearing q := by
    rw [← a.angle,← a.angle,← div_eq_one,← tick_sub]
    apply tick_iff.mpr
    refine ⟨k,?_⟩
    simp [Sun.diff,coord] at h ⊢
    linarith
  simp only [peak,mixedOrbit,supply]
  have he : M.bearing (p.go (!b) i)=M.bearing (q.go (!b) i) := by
    by_cases hi : i=0
    · rw [hi,M.bearing_l,M.bearing_l,ht]
    by_cases hj : i=1
    · rw [hj,M.bearing_r,M.bearing_r,ht]
    simpa only [Site.go,hi,hj,ite_false] using ht
  rw [he]

theorem fits_peak (hn : ¬M.E 64 0) (hs : M.Strip s) (q : Col)
    (hu : (a.peak hc v).q q=1) : ∃ n : ℤ, Sun.Fits ⟨x,y,s⟩ q n := by
  have hh : 9<M.h := by have := M.six a.mix;have := M.nine;omega
  obtain ⟨n,he⟩ := hs.support hh hn (M.bearing_mem (pole q)) (a.angle (pole q))
    (a.incoming hc v q hu) (Sun.close (pole q)) (tagged q)
  refine ⟨n,?_⟩
  simpa only [Sun.Fits,coord,Sun.width,apply_ite,Int.cast_ofNat] using he

def world (hn : ¬M.E 64 0) (hs : M.Strip s) : World where
  v := ⟨x,y,s⟩
  D := a.peak hc v
  avoid := a.avoid profile (by simp [profile])
  same := a.agrees_at hc v
  fit := a.fits_peak hc v hn hs
  window p hu k := by
    have hh : _ := Mix.Play.bands (v:=⟨x,y,s⟩) p k win (by
      intro t hl ht he
      change tick t=tick (coord ⟨x,y,0⟩ p) at he
      rw [a.angle] at he
      by_contra h
      norm_num [win] at hl ht
      exact (M.upper_seed hc v).2 _ (by linarith) (by linarith) h (by rw [he];exact hu))
    exact hh.imp_right (fun h => h.imp_right (fun hh => hh.2.2))

end Normal
end Hepta.Mirror.Hub

