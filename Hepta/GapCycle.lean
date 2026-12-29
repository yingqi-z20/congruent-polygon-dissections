module
public import Hepta.GapSorted

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

open Gap

def Along (x y z : ℝ) := 0<x ∧ 0<y ∧ 0<z ∧ x+y+z=1 ∧ tick x=M.a ∧ tick (x+y)=M.b

variable {x y z : ℝ}

theorem Along.next {M : Hub} (h : M.Along x y z) (hr : M.rev=false) :
    (M.next hr).Along y z x := by
  obtain ⟨hx,hy,hz,hs,ha,hb⟩ := h
  refine ⟨hy,hz,hx,by linarith,?_,?_⟩
  · rw [M.next_a,← ha,← hb,← tick_sub,add_sub_cancel_left]
  rw [M.next_b,← ha,← back_turn]
  congr 1
  linarith

theorem disordered (hr : M.rev=false) (hn : ¬M.AP) (h : M.Along x y z) :
    x≠y ∧ ¬(x<y ∧ y<z) ∧ ¬(z<y ∧ y<x) := by
  obtain ⟨hx,hy,hz,hs,ha,hb⟩ := h
  refine ⟨?_,M.no_middle_peak hr hn hx hz hs ha hb⟩
  intro he
  exact hn (.inr ⟨hr,.inl (by rw [← ha,← hb,pow_two,tick_add,he])⟩)

theorem no_sequence (hr : M.rev=false) (hn : ¬M.AP) (h : M.Along x y z) : False := by
  have hr' := M.next_rev hr
  have hn' := M.next_not_ap hr hn
  obtain ⟨hxy,h₁,h₂⟩ := M.disordered hr hn h
  obtain ⟨hyz,h₃,h₄⟩ := (M.next hr).disordered hr' hn' (h.next hr)
  obtain ⟨hzx,h₅,h₆⟩ := ((M.next hr).next hr').disordered ((M.next hr).next_rev hr')
    ((M.next hr).next_not_ap hr' hn') ((h.next hr).next hr')
  rcases hxy.lt_or_gt with a|a <;> rcases hyz.lt_or_gt with b|b <;>
    rcases hzx.lt_or_gt with c|c <;> first | linarith | tauto

theorem direct_ap (hr : M.rev=false) : M.AP := by
  by_contra hn
  obtain ⟨x,hx,hx',ha⟩ := tick_in M.a
  obtain ⟨y,hy,hy',hb⟩ := tick_in M.b
  obtain ⟨hu,hv,hw⟩ := M.first_two
  have hx₀ : 0<x := hx.lt_of_ne fun he => hu (by rw [← ha,← he,tick_zero,one_pow])
  have hy₀ : 0<y := hy.lt_of_ne fun he => hv (by rw [← hb,← he,tick_zero,one_pow])
  have hh : x≠y := fun he => hw (by rw [← ha,← hb,he])
  rcases hh.lt_or_gt with h|h
  · exact M.no_sequence hr hn (x:=x) (y:=y-x) (z:=1-y)
      ⟨hx₀,by linarith,by linarith,by linarith,ha,by rwa [add_sub_cancel]⟩
  exact M.swap.no_sequence hr (M.swap_not_ap hn) (x:=y) (y:=x-y) (z:=1-x)
    ⟨hy₀,by linarith,by linarith,by linarith,hb,by rw [add_sub_cancel];exact ha⟩

end Hepta.Mirror.Hub

