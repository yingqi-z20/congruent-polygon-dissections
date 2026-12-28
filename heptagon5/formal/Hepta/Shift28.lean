module
public import Hepta.SixCoordinates

@[expose] public section
noncomputable section
namespace Hepta.Q28

variable {P : Frame 28} {s : Standard P}

namespace Standard
variable (s : Standard P)

theorem move0 (b j z) :
    P.move (s.e 0) (s.view b j z) = s.view b j z := by
  simp [Frame.move,view,s.first,s.dir0]

theorem move1 (j z) :
    P.move (s.e 1) (s.view false j z) = s.view false j (z+1) := by
  simp [Frame.move,view,s.second,s.dir1,power_add,mul_assoc,show s.power 1 = s.r by
    simpa using s.power_nat 1]

theorem move2 (j z) :
    P.move (s.e 2) (s.view false j z) = s.view false j (z+3) := by
  simp [Frame.move,view,s.third,s.dir2,power_add,mul_assoc,show s.power 3 = s.r^3 by
    simpa using s.power_nat 3]

theorem back1 (j z) :
    P.move (s.e 1) (s.view true j z) = s.view true j (z-1) := by
  simp [Frame.move,view,s.second,s.dir1,power_sub,mul_assoc,show s.power 1 = s.r by
    simpa using s.power_nat 1]

theorem back2 (j z) :
    P.move (s.e 2) (s.view true j z) = s.view true j (z-3) := by
  simp [Frame.move,view,s.third,s.dir2,power_sub,mul_assoc,show s.power 3 = s.r^3 by
    simpa using s.power_nat 3]

theorem move3 (b j z) :
    P.move (s.e 3) (s.view b j z) = s.view (!b) j z := by
  simp [Frame.move,view,s.fourth,s.dir3]

theorem move4 (j z) :
    P.move (s.e 4) (s.view false j z) = s.view true (j+1) z := by
  simp [Frame.move,view,s.fifth,s.dir4,pow_succ,mul_right_comm]

theorem back4 (j z) :
    P.move (s.e 4) (s.view true (j+1) z) = s.view false j z := by
  simp only [Frame.move,view,s.fifth,s.dir4,ite_true,pow_succ]
  rw [mul_right_comm _ (s.power z),mul_inv_cancel_right]
  rfl

end Standard

namespace Residue
variable (u : Residue s)

def wt (b : Bool) (j : ℕ) (z : E) (i : Fin 5) := rt (u.project (P.entry (s.view b j z) i))

theorem plain (j z i) : u.wt false j z i =
    rt (proj (u.pair (P.shift i)).1 (u.pair (P.shift i)).2 j) := by
  simp [wt,P.entry_def,Standard.view,project_view]

theorem back (j z i) : u.wt true j z i =
    rt (proj (u.pair (P.shift i)).1 (-(u.pair (P.shift i)).2) j) := by
  simp [wt,P.entry_def,Standard.view,project_view,refl]

theorem wt0 (b j z) : u.wt b j z (s.e 0) = 1 := by
  simp [wt,P.entry_def,s.start]

theorem wt1 (j z) : u.wt false j z (s.e 1) = rt (proj u.data.a u.data.b j) := u.plain j z _
theorem wt2 (j z) : u.wt false j z (s.e 2) = rt (proj u.data.c u.data.d j) := u.plain j z _
theorem wb1 (j z) : u.wt true j z (s.e 1) = rt (proj u.data.a (-u.data.b) j) := u.back j z _
theorem wb2 (j z) : u.wt true j z (s.e 2) = rt (proj u.data.c (-u.data.d) j) := u.back j z _

theorem wt3 (b j z) : u.wt b j z (s.e 3) = rt (proj u.data.e 0 j) := by
  cases b
  · rw [plain,pair_axis0]; rfl
  · rw [back,pair_axis0,neg_zero]; rfl

theorem wt4 (j z) : u.wt false j z (s.e 4) = rt (proj u.data.f u.data.f j) := by
  rw [plain,pair_axis1]; rfl

theorem wb4 (j z) : u.wt true (j+1) z (s.e 4) = rt (proj u.data.f u.data.f j) := by
  rw [← u.wt4 j z,wt,wt,P.entry_def,P.entry_def]
  simp only [Standard.view,ite_true,Bool.false_eq_true,ite_false,pow_succ]
  rw [mul_right_comm _ s.d (s.power z),← P.spin_spin,s.axis1]

end Residue
end Hepta.Q28

