module
public import Hepta.TipAngles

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


/-- Use the branch cut at -x. Neither admissible interval crosses it. -/
theorem Avoids.split (h : Avoids x y t) (hl : 0≤t+x) (hu : t+x<1) :
    -x<t ∧ t<5/7-x ∧ (t<1-y ∨ 1-y+2/7<t) := by
  have a := h.1 0
  have b := h.1 1
  have c := h.2 1
  norm_num only [Int.cast_zero,Int.cast_one] at a b c
  refine ⟨?_,?_,?_⟩
  · rw [abs_of_nonneg (by linarith)] at a;linarith
  · rcases lt_abs.mp b with hb|hb <;> linarith
  rcases lt_abs.mp c with hc|hc
  · right;linarith
  left;linarith

theorem Avoids.not_two (h : Avoids x y t) (hl : 0≤t+x) (hu : t+x<1)
    (hs : 1/7<x+1-y) (ht : x+1-y<2/7) (h' : Avoids x y (t+2/7)) : False := by
  obtain ⟨h₁,h₂,h₃⟩ := h.split hl hu
  obtain ⟨_,h₄,h₅⟩ := h'.split (by linarith) (by linarith)
  rcases h₃ with u|u <;> rcases h₅ with v|v <;> linarith

theorem Avoids.next (h : Avoids x y t) (hl : 0≤t+x) (hu : t+x<1)
    (ht : x+1-y<2/7) (h' : Avoids x y (t+1/7))
    (hh : 1/7 < |t+1/7+y-(1:ℤ)|) : 1-y+2/7<t ∧ t<4/7-x := by
  obtain ⟨h₁,h₂,h₃⟩ := h.split hl hu
  obtain ⟨_,h₄,h₅⟩ := h'.split (by linarith) (by linarith)
  norm_num only [Int.cast_one] at hh
  refine ⟨h₃.resolve_left ?_,by linarith⟩
  intro hq
  rcases h₅ with v|v
  · rcases lt_abs.mp hh with w|w <;> linarith
  linarith

theorem crest_pick (M : Hub) (e : ℝ) (hp : p^7=1) :
    ∃ t : ℝ, 0≤t+e ∧ t+e<1 ∧ M.crest t=p := by
  obtain ⟨d,hd⟩ := direction (show ‖(M.u:ℂ)‖=‖p‖ by rw [Circle.norm_coe,unit7 hp])
  obtain ⟨s,hs,hu,he⟩ := tick_in (d*tick e)
  refine ⟨s-e,by linarith,by linarith,?_⟩
  rw [crest,tick_sub,he,mul_div_cancel_right,mul_comm,hd]

theorem crest_step (M : Hub) (t : ℝ) (i : ℕ) :
    M.crest (t+i/7)=M.crest t*V i := by
  have he : (tick (i/7):ℂ)=V i := by rw [ray_tick,V];congr 1;ring
  rw [crest,crest,tick_add,Circle.coe_mul,he,mul_assoc]

theorem vertex_step (i j : ℕ) : V i*V j=V (i+j) := by
  rw [Mix.vertex,Mix.vertex,Mix.vertex,←pow_add,Nat.mul_add]

theorem vertex_other (i j : ℕ) (h : i+j=7) : V i=conj (V j) := by
  rw [Mix.vertex,Mix.vertex,← Mix.h.reverse (6*i) (6*j) (by omega)]

theorem vertex_back (i j : ℕ) : conj (V (i+j))*V j=conj (V i) := by
  rw [← vertex_step,map_mul,mul_assoc,← inv_eq_conj (unit7 (vertex_seven j)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mp ((unit7 (vertex_seven j)).trans_ne one_ne_zero)),mul_one]

end Hepta.Mirror.Hub
