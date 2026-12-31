module

public import Poly.HexStripSigns

@[expose] public section

/-! Signed integer movements of the two polygonal edges of a strip. -/
noncomputable section
namespace Poly.HexStrip.Rows
open Hepta Set HexArrows

variable {k m : ℕ} (R : Rows 4 k m)

def vertex (s : Fin k) (t : ℕ) : ℂ :=
  if ht : t < m then R.T.p (s,⟨t,ht⟩) else R.tipEnd s

theorem vertex_zero (s : Fin k) : R.vertex s 0 = R.base s := by
  rw [vertex,dite_eq_left R.hm]; rfl

theorem vertex_last (s : Fin k) : R.vertex s m = R.tipEnd s := by simp [vertex]

theorem vertex_at (s : Fin k) (l : Fin m) : R.vertex s l.val = R.T.p (s,l) := by
  rw [vertex,dite_eq_left l.isLt]

theorem vertex_next (s : Fin k) (l : Fin m) :
    R.vertex s (l.val+1) = R.T.p (s,l) + R.T.v (s,l) := by
  by_cases h : l.val+1 < m
  · rw [vertex,dite_eq_left h,R.link s l.val h]
  · have e : l = R.last := Fin.ext (by simp only [last]; omega)
    rw [vertex,dite_eq_right h,e,tipEnd]

def move (x : Vec) (i : Dir) (d : ℤ) : Vec := fun j => x j + if j = i then d else 0

namespace PerpData
variable {R} (D : R.PerpData)

def point (z : ℂ) : Vec := fun j => ⌊(D.M:ℝ) * R.X z j⌋

theorem point_cast {z : ℂ} {j : Dir} (h : R.X z j ∈ grid D.M) :
    (D.point z j : ℝ) = D.M * R.X z j := by
  obtain ⟨a,he⟩ := h
  rw [point,he,Int.floor_intCast]

def pos (s : Fin k) (t : ℕ) : Vec := D.point (R.vertex s t)
def top (s : Fin k) (t : ℕ) : Vec := D.point (R.vertex s t + R.sweep s)

theorem pos_cast (red : R.Reduced) (s : Fin k) (t : ℕ) (j : Dir) :
    (D.pos s t j:ℝ) = D.M * R.X (R.vertex s t) j := by
  apply D.point_cast
  unfold vertex
  split
  · exact D.vertices red _ _ _
  · exact D.end_mem red _ _

theorem shift (s : Fin k) (t : ℕ) (j : Dir) :
    R.X (R.vertex s t + R.sweep s) j = R.X (R.vertex s t) j +
      if j = R.axis s then (R.orient s:ℝ) * R.w else 0 := by
  unfold X Paving.lift vertex
  split
  · rename_i h
    rw [sweep,← R.same s ⟨t,h⟩ R.first,Paving.Coord.fst,R.A.delta_u R.hn,R.hu,R.sweep_length]
  · rw [sweep,tipEnd,← R.same s R.last R.first,add_right_comm,
      Paving.Coord.both,Paving.Coord.snd,R.A.delta_u R.hn,R.hu,R.sweep_length,add_right_comm]

theorem top_eq (s : Fin k) (t : ℕ) :
    D.top s t = move (D.pos s t) (R.axis s) (R.orient s * D.H) := by
  funext j
  rw [top,point,shift,mul_add,move,pos,point]
  by_cases h : j = R.axis s
  · rw [ite_eq_left h,ite_eq_left h,mul_left_comm,D.width_eq,← Int.cast_natCast D.H,← Int.cast_mul,
      Int.floor_add_intCast]
  · rw [ite_eq_right h,ite_eq_right h,mul_zero,add_zero,add_zero]

theorem next_eq {a : Fin m → ℕ} (ha : ∀ l, D.M * R.L l = (a l : ℝ))
    (s : Fin k) (l : Fin m) :
    D.pos s (l.val+1) = move (D.pos s l.val) (R.A.V (s,l))
      (R.sense s * turnSign (R.axis s) (R.A.V (s,l)) * a l) := by
  funext j
  rw [move,pos,pos,point,point,R.vertex_next,R.vertex_at]
  unfold X Paving.lift
  rw [Paving.Coord.snd,R.A.delta_v R.hn,mul_add]
  by_cases h : j = R.A.V (s,l)
  · rw [ite_eq_left h,ite_eq_left h,R.trace_length,mul_left_comm,ha,
      ← Int.cast_natCast (a l),← Int.cast_mul,Int.floor_add_intCast]
  · rw [ite_eq_right h,ite_eq_right h,mul_zero,add_zero,add_zero]

end PerpData
variable {R} {D : R.PerpData}

theorem Lattice.pos_next (B : Lattice D) (s : Fin k) (l : Fin m) :
    D.pos s (l.val+1) = move (D.pos s l.val) (R.A.V (s,l))
      (R.sense s * turnSign (R.axis s) (R.A.V (s,l)) * B.a l) := D.next_eq B.lengths s l

theorem OddData.pos_next (O : OddData D) (s : Fin k) (l : Fin m) :
    D.pos s (l.val+1) = move (D.pos s l.val) (R.A.V (s,l))
      (R.sense s * turnSign (R.axis s) (R.A.V (s,l)) * O.a l) := D.next_eq O.lengths s l

end Poly.HexStrip.Rows
