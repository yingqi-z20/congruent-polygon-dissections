module

public import Poly.HexStripCommute
public import Poly.HexStripPath

@[expose] public section

/-! Discrete steps between *arbitrary* points along a common grid line.
The increment telescopes through an intersection inside a longer side.
Only the endpoints of full steps need known integer displacements. -/

noncomputable section
namespace Poly.HexStrip.Rows.Oct
open Set Hepta
variable {k m : ℕ} {R : Rows 4 k m} {D : R.PerpData} {G : Type} [Group G]

def travel (D : R.PerpData) (g : Dir → G) (i : Dir) (x y : ℂ) : G :=
  g i ^ (D.point y i - D.point x i)

theorem travel_self (D : R.PerpData) (g : Dir → G) (i : Dir) (x : ℂ) :
    travel D g i x x = 1 := by simp [travel]

theorem travel_chain (D : R.PerpData) (g : Dir → G) (i : Dir) (x y z : ℂ) :
    travel D g i x y * travel D g i y z = travel D g i x z := by
  rw [travel,travel,travel,← zpow_add]
  congr 1
  abel

theorem travel_rev (D : R.PerpData) (g : Dir → G) (i : Dir) (x y : ℂ) :
    (travel D g i x y)⁻¹ = travel D g i y x := by rw [travel,travel,← zpow_neg,neg_sub]

def wide (D : R.PerpData) (g : Dir → G) (s : Fin k) : G :=
  (g (R.axis s)) ^ (R.orient s * (D.H:ℤ))

def runTo (O : OddData D) (g : Dir → G) (s : Fin k) (n : ℕ) : G :=
  (((List.finRange m).take n).map (O.leg g s)).prod

def Flat (O : OddData D) (g : Dir → G) : Prop :=
  ∀ s, wide D g s * runTo O g s m = runTo O g s m * wide D g s

variable (O : OddData D) (g : Dir → G) (s : Fin k) (l : Fin m)

theorem run_zero : runTo O g s 0 = 1 := by simp [runTo]

theorem run_next : runTo O g s (l.val+1) = runTo O g s l.val * O.leg g s l := by
  rw [runTo,runTo,List.take_succ_eq_append_getElem (by simp),List.map_append,
    List.prod_append,List.getElem_finRange]
  simp

theorem run_last (z : Dir → G) (h : Relations g z O.word) :
    wide D g s * runTo O g s m = z (R.axis s) * (runTo O g s m * wide D g s) := by
  simpa only [wide,runTo,List.take_of_length_le (show (List.finRange m).length ≤ m by simp)]
    using O.commute g z h s

theorem step_wide (D : R.PerpData) (g : Dir → G) (s : Fin k) (j : ℕ) :
    travel D g (R.axis s) (R.vertex s j) (R.vertex s j + R.sweep s) = wide D g s := by
  change g _ ^ (D.top s j _ - D.pos s j _) = _
  rw [D.top_eq,move,ite_eq_left rfl,add_sub_cancel_left]
  rfl

theorem step_leg :
    travel D g (R.A.V (s,l)) (R.vertex s l.val) (R.vertex s (l.val+1)) = O.leg g s l := by
  change g _ ^ (D.pos s (l.val+1) _ - D.pos s l.val _) = _
  rw [O.pos_next,move,ite_eq_left rfl,add_sub_cancel_left]
  rfl

theorem step_other :
    travel D g (R.A.V (s,l)) (R.vertex s l.val + R.sweep s)
      (R.vertex s (l.val+1) + R.sweep s) = O.leg g s l := by
  change g _ ^ (D.top s (l.val+1) _ - D.top s l.val _) = _
  rw [D.top_eq,D.top_eq,O.pos_next,move,move,move,ite_eq_left rfl,
    ite_eq_right (R.leg_ne s l).symm,add_zero,add_zero,add_sub_cancel_left]
  rfl

theorem step_vertex (D : R.PerpData) (g : Dir → G) (i : Dir) :
    travel D g i (root 8 ^ i.val) (root 8 ^ (i.val+1)) = g i ^ D.M := by
  have hi : i.val+1 ≤ 4 := i.isLt
  rw [travel,PerpData.point,PerpData.point,X,X,Paving.lift,Paving.lift,
    Paving.Coord.vertex _ R.hn _ hi,Paving.Coord.vertex _ R.hn _ i.isLt.le]
  simp

theorem step_opposite (D : R.PerpData) (g : Dir → G) (i : Dir) :
    travel D g i (-(root 8 ^ i.val)) (-(root 8 ^ (i.val+1))) = (g i ^ D.M)⁻¹ := by
  have hi : i.val+1 ≤ 4 := i.isLt
  rw [travel,PerpData.point,PerpData.point,X,X,Paving.lift,Paving.lift,
    Paving.Coord.opposite _ R.hn _ hi,Paving.Coord.opposite _ R.hn _ i.isLt.le]
  simp

end Poly.HexStrip.Rows.Oct
