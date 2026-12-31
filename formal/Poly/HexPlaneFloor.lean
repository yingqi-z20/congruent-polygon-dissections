module

public import Poly.HexPlaneArithmetic

@[expose] public section

/-! A floor-function test for rectangle projections. It counts crossings of
a family of equally spaced lines including the correct endpoint convention. -/

noncomputable section
namespace Poly.HexArrows
open HexStrip

def stair (q : ℕ) (x : ℝ) : ℝ := ⌊q*x⌋

@[simp] theorem stair_zero (q : ℕ) : stair q 0 = 0 := by simp [stair]
@[simp] theorem stair_one (q : ℕ) : stair q 1 = q := by simp [stair]

theorem stair_jump {q : ℕ} {x y : ℝ} (h : OnGrid q (y-x)) :
    stair q y - stair q x = q*(y-x) := by
  obtain ⟨z,h⟩ := h
  have he : q*y = q*x + (z:ℝ) := by rw [← h]; ring
  rw [stair,stair,h,he,Int.floor_add_intCast,Int.cast_add,add_sub_cancel_left]

theorem stair_inc {q : ℕ} {x a : ℝ} (h : (q:ℝ)*|a| = 1) :
    inc (stair q) x a = 1 := by
  rw [inc_endpoints,stair_jump]
  · have he := inc_endpoints id x a
    rw [inc_id] at he
    exact (congrArg (fun y : ℝ => (q:ℝ)*y) he.symm).trans h
  · have he := inc_endpoints id x a
    rw [inc_id] at he
    exact ⟨1,by rw [← show |a| = max x (x+a) - min x (x+a) from he,h,Int.cast_one]⟩

theorem stair_inc_int (q : ℕ) (x a : ℝ) : ∃ z : ℤ, inc (stair q) x a = z := by
  rw [inc_endpoints,stair,stair]
  exact ⟨_,(Int.cast_sub ..).symm⟩

end Poly.HexArrows
