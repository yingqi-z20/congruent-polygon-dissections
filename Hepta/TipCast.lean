module
public import Hepta.TipEndRule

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
theorem dir_eq (p q : Site) (k : ℤ) (h : coord ⟨x,y,t⟩ (Sun.diff p q)=k) :
    M.bearing p=M.bearing q := by
  rw [← a.angle,← a.angle,← div_eq_one,← tick_sub]
  apply tick_iff.mpr
  refine ⟨k,?_⟩
  simp [Sun.diff,coord] at h ⊢
  linarith

theorem tip_period (u : Site) : tick (coord ⟨x,y,t⟩ u)^M.h=1 := by
  have he : tick (coord ⟨x,y,t⟩ u)=M.bearing u := a.angle u
  rw [he,M.bearing_mem]

include hc
/-- Each vertex gets one germ, chosen before testing any of the finitely many columns. -/
theorem cast_tip (A : Chart) (closed : Tip.Closed A) (pos : 0<A.m)
    (bounds : Satisfies ⟨x,y,t⟩ A.rows)
    (pins : ∀ i : ℕ, i<A.m → M.Pin (t+i/7))
    (marks : ∀ q∈A.marks, M.Guided (tick (coord ⟨x,y,t⟩ q))) : False := by
  have ht := a.nonzero hc
  have hh := a.remote_h
  choose V hv using fun i (hi : i<A.m) => (pins i hi).choose hh ht
  let lamps (i : ℕ) (hi : i<A.m) := M.mixedOrbit (V i hi) (M.L.f 0).symm a.mix
    (M.forks _ _ 1 ((pins i hi).alone (V i hi))).1
  let D (i : ℕ) := if hi : i<A.m then lamps i hi else lamps 0 pos
  have dq (i : ℕ) (hi : i<A.m) (u : Col) :
      (D i).q u=M.q (V i hi) (M.L.f 0).symm (M.bearing u.pt) u.b := by
    rw [show D i=lamps i hi from dite_eq_left hi];rfl
  have dr (i : ℕ) (hi : i<A.m) (u : Site) :
      (D i).occ u=M.occ (V i hi) (M.L.f 0).symm (M.bearing u) := by
    rw [show D i=lamps i hi from dite_eq_left hi];rfl
  have qt (i : ℕ) (hi : i<A.m) (u : Site) (b : Bool) :
      (D i).q ⟨u,b⟩=M.q (V i hi) (M.L.f 0).symm (tick (coord ⟨x,y,t⟩ u)) b := by
    rw [dq i hi];exact congrArg (fun d => M.q (V i hi) (M.L.f 0).symm d b) (a.angle u).symm
  refine Tip.World.sound (A:=A)
    ⟨⟨x,y,t⟩,D,pos,bounds,?_,?_,?_,?_,?_,?_⟩ closed
  · intro i hi
    rw [dq i hi]
    simpa [bearing,Gap.origin] using (pins i hi).alone (V i hi)
  · intro i hi p q k h b j
    have ht := a.dir_eq p q k h
    rw [dq i hi,dq i hi]
    simp only [supply]
    have he : M.bearing (p.go (!b) j)=M.bearing (q.go (!b) j) := by
      by_cases h₁ : j=0
      · rw [h₁,M.bearing_l,M.bearing_l,ht]
      by_cases h₂ : j=1
      · rw [h₂,M.bearing_r,M.bearing_r,ht]
      simpa only [Site.go,h₁,h₂,ite_false] using ht
    rw [he]
  · intro i hi j hj p q k h h₁ h₂ n
    rw [qt i hi] at h₁
    rw [dq j hj] at h₂
    change M.q (V j hj) (M.L.f 0).symm (M.bearing q) true=1 at h₂
    rw [← a.dir_eq p q k h,← a.angle] at h₂
    exact Safe.mirror (pins i hi) (pins j hj) hh (hv i hi) (a.tip_period p) h₁ h₂ n
  · intro i hi p hp q hq k n
    rw [dr i hi,← a.angle] at hp
    exact (pins i hi).reach hh (a.tip_period p) (a.tip_period q) (marks q hq) hp k n
  · intro i hi p q hp hq k n hl hr
    rw [qt i hi] at hp hq
    refine (pins i hi).span (v:=V i hi) ht ?_ ?_ hl hr
    · rw [minus_int];exact hp
    rw [minus_int];exact hq
  · intro hm i hi p hp n
    rw [qt i hi] at hp
    have h₀ : M.Pin t := by simpa using pins 0 pos
    have h₂ : M.Pin (t+2/7) := by simpa using pins 2 (by omega)
    exact h₀.edge h₂ hc (a.top_half hc) (hi.trans_eq hm) (pins i hi) hp n

end Normal
end Hepta.Mirror.Hub

