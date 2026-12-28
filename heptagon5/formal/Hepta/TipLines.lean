module
public import Hepta.TipCast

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


/-- A first vertex and its successor(s) in the X-copy. -/
def Pins (M : Hub) (t : ℝ) (m : ℕ) := ∀ i : ℕ, i<m → M.Pin (t+i/7)

theorem strip_pins (h : M.Strip t) : Pins M (t+1/2-1/7) 3 := by
  intro i hi
  apply M.pin_iff.mpr
  rw [show t+1/2-1/7+i/7=t+1/2+((i:ℝ)/7-1/7) by ring]
  apply h
  interval_cases i <;> norm_num [peg]

include a hc
theorem no_half (he : x+y=1/2) (hx : 1/7<x) (hu : x<1/6)
    (hs : M.Strip t) (hl : 2*x-2/7<t) (ht : t+x<3/14) : False := by
  refine a.cast_tip hc chartH3 chartH3_closed (by decide) ?_ (strip_pins hs) ?_
  · simp [chartH3,Satisfies,Row.ok,Row.eval]
    repeat' first | constructor | linarith
  simp [chartH3]

theorem no_three (hx : x<1/21) (he : x=5*y-4 ∨ y=5/6)
    (hl : 0≤t) (ht : t≤1) (hs : Pins M t 3) : False := by
  have := a.xp
  rcases he with he|he
  · refine a.cast_tip hc chartF3 chartF3_closed (by decide) ?_ hs ?_
    · simp [chartF3,Satisfies,Row.ok,Row.eval]
      repeat' first | constructor | linarith
    intro q hq
    exact a.guided_at hc (q:=q) (fun v => a.f_marks hc v he hx q hq)
  have hb := a.refine_sixth hc he hx
  refine a.cast_tip hc chartS3 chartS3_closed (by decide) ?_ hs ?_
  · simp [chartS3,Satisfies,Row.ok,Row.eval]
    repeat' first | constructor | linarith
  intro q hq
  exact a.guided_at hc (q:=q) (fun v => a.s_marks hc v he hb q hq)

theorem no_two (hx : x<1/21) (he : x=5*y-4 ∨ y=5/6)
    (hl : 1-y+2/7<t) (ht : t<4/7-x) (hs : Pins M t 2) : False := by
  have := a.xp
  have := a.bounded
  rcases he with he|he
  · refine a.cast_tip hc chartF2 chartF2_closed (by decide) ?_ hs ?_
    · simp [chartF2,Satisfies,Row.ok,Row.eval]
      repeat' first | constructor | linarith
    intro q hq
    have hm : chartF2.marks ⊆ seedF.want := by decide
    exact a.guided_at hc (q:=q) (fun v => a.f_marks hc v he hx q (hm hq))
  have hb := a.refine_sixth hc he hx
  refine a.cast_tip hc chartS2 chartS2_closed (by decide) ?_ hs ?_
  · simp [chartS2,Satisfies,Row.ok,Row.eval]
    repeat' first | constructor | linarith
  intro q hq
  have hm : chartS2.marks ⊆ seedS.want := by decide
  exact a.guided_at hc (q:=q) (fun v => a.s_marks hc v he hb q (hm hq))

end Normal
end Hepta.Mirror.Hub

