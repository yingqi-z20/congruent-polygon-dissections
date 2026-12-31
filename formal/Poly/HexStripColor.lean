module

public import Poly.HexStripIntegralFlux

@[expose] public section

/-! An explicit integer primitive for the four-dimensional alternating
coloring. The mixed edge differences give the desired face values
exactly, hence in particular modulo four. No cubical homology is needed. -/

noncomputable section
namespace Poly.HexStrip.Rows

def β (u : ℤ) : ℤ := (u/2) % 2
def χ (u : ℤ) : ℤ := 1 - 2 * β u

def cross (x : Vec) (i : Dir) := χ (x (i+1)) * χ (x (i+3))

def stripe (i : Dir) : ℤ := if i.val % 2 = 0 then 1 else -1

def color (i : Dir) (x : Vec) : ℤ :=
  if i = 0 then 0 else
  if i = 1 then β (x 1) * β (x 0) * χ (x 2) * χ (x 3) else
  if i = 2 then -β (x 2) * β (x 1) * χ (x 3) else
    β (x 3) * (β (x 0) * χ (x 1) * χ (x 2) + β (x 2))

theorem color_outer {M : ℕ} (h : M % 4 = 2) : outer M color = 2 := by
  have hm : β (M:ℤ) = 1 := by unfold β; omega
  have h0 : β 0 = 0 := by decide
  unfold outer
  rw [Fin.sum_univ_four]
  norm_num [color,χ,plus,minus,hm,h0]

set_option maxHeartbeats 1000000 in
theorem color_face {i j : Dir} (h : i ≠ j) (x : Vec) (a b : ℤ) :
    let y := move x j b
    2 * (rectangle (color i) x (move x i a) y (move y i a) -
      rectangle (color j) x (move x i a) y (move y i a)) =
    stripe i * (β (x i+a)-β (x i)) * χ (x (i+2)) * (cross x i - cross y i) := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
    norm_num [rectangle,color,move,stripe,cross,χ]
  all_goals ring

end Poly.HexStrip.Rows
