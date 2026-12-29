module
public import Hepta.MixTheta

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

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}


structure Pose (m : ℕ) (δ d p q : ℝ) : Prop where
  rev : M.rev=true
  chord : M.Chord m δ
  low : -1≤q
  high : q≤1
  a : (M.a:ℂ)=ray (p+d)
  b : (M.b:ℂ)=ray (p-d)
  u : (M.u:ℂ)=ray (p+δ-q)

theorem position {m : ℕ} {δ d p : ℝ} (hr : M.rev=true) (h : M.Chord m δ)
    (ha : (M.a:ℂ)=ray (p+d)) (hb : (M.b:ℂ)=ray (p-d)) :
    ∃ q, M.Pose m δ d p q := by
  obtain ⟨q,hl,hu,he⟩ := wrap_theta M.u p δ
  exact ⟨q,hr,h,hl,hu,ha,hb,he⟩

variable {M} {m i : ℕ} {δ d r q : ℝ}

theorem Chord.seven (h : M.Chord m δ) (i : ℕ) :
    ray (δ+(2*i-m)/7)^7=1 := by
  rcases h.orient with he|he
  · rw [he,show (m:ℝ)/7+(2*i-m)/7=2*i/7 by ring]
    exact vertex_seven i
  rw [he,show -((m:ℝ)/7)+(2*i-m)/7=2*i/7-2*m/7 by ring,ray_sub,div_pow,
      show ray (2*i/7)^7=1 from vertex_seven i,show ray (2*m/7)^7=1 from vertex_seven m,div_one]

namespace Pose
variable (h : M.Pose m δ d r q)
include h

theorem high_order : 9<M.h := by have := M.six h.rev;have := M.nine;omega

theorem fence (hd : d<2/7) (hs : ∀ j : ℕ, m<j → j≤3 → M.Full (V j)) :
    d+|q|≤m/7 := by
  have hp : q+d≤m/7 := by
    apply angle_fence h.chord.size h.high hd
    intro i j hi hj ht
    have he := M.left_norm h.high_order (vertex_seven j) (h.chord.seven i)
      (hs _ hj ht) (h.chord.row i hi)
    rw [h.u,h.a,V,ray_ratio] at he
    have ha := angle_lower he
    rw [show q+(2*i-m)/7-2*j/7+d= -(r+δ-q-(r+d)+2*j/7-(δ+(2*i-m)/7)) by ring,abs_neg]
    exact ha
  have hn : -q+d≤m/7 := by
    apply angle_fence h.chord.size (by linarith [h.low]) hd
    intro i j hi hj ht
    have he := M.right_norm h.high_order (vertex_seven j) (h.chord.seven (m-i))
      (hs _ hj ht) (h.chord.row _ (Nat.sub_le _ _))
    rw [h.u,h.b,V,← ray_neg,ray_ratio,Nat.cast_sub hi] at he
    rw [show -q+(2*i-m)/7-2*j/7+d=r+δ-q-(r-d)+ -(2*j/7)-(δ+(2*((m:ℝ)-i)-m)/7) by ring]
    exact angle_lower he
  rw [abs_eq_max_neg,add_max,max_le_iff]
  constructor <;> linarith

end Pose
end Hepta.Mirror.Hub

