module
public import Hepta.PairX42

@[expose] public section
noncomputable section
namespace Hepta.X42

variable {P : Frame 42} {s : Standard P}

namespace Standard
variable (s : Standard P)

theorem move0 (b j z) :
    P.move (s.e 0) (s.view b j z) = s.view b j z := by
  simp [Frame.move,view,s.first,s.dir0]

theorem power1 : s.power 1 = s.r := by simpa using s.power_nat 1
theorem power3 : s.power 3 = s.r^3 := by simpa using s.power_nat 3

theorem move1 (j z) :
    P.move (s.e 1) (s.view false j z) = s.view false (j+1) (z+1) := by
  simp [Frame.move,view,s.second,s.dir1,s.z_eq,power_add,s.power1,pow_add]
  simp only [mul_assoc,mul_left_comm,mul_comm]

theorem back1 (j z) :
    P.move (s.e 1) (s.view true j z) = s.view true (j+5) (z-1) := by
  simp [Frame.move,view,s.second,s.dir1,s.z_eq,power_sub,s.power1,pow_add,s.d_inv]
  simp only [mul_assoc,mul_left_comm,mul_comm]

theorem move2 (j z) :
    P.move (s.e 2) (s.view false j z) = s.view false (j+1) (z-1) := by
  simp [Frame.move,view,s.third,s.dir2,s.z_pow,power_sub,s.power1,pow_add]
  simp only [mul_assoc,mul_left_comm,mul_comm]

theorem back2 (j z) :
    P.move (s.e 2) (s.view true j z) = s.view true (j+5) (z+1) := by
  simp [Frame.move,view,s.third,s.dir2,s.z_pow,power_add,s.power1,pow_add,s.d_inv]
  simp only [mul_assoc,mul_left_comm,mul_comm]

theorem move4 (j z) :
    P.move (s.e 4) (s.view false j z) = s.view true (j+3) (z+3) := by
  simp [Frame.move,view,s.fifth,s.dir4,s.z_eq,power_add,s.power3,pow_add,mul_pow]
  simp only [mul_assoc,mul_left_comm]

theorem back4 (j z) :
    P.move (s.e 4) (s.view true j z) = s.view false (j+3) (z-3) := by
  simp [Frame.move,view,s.fifth,s.dir4,s.z_eq,power_sub,s.power3,pow_add,mul_pow,s.d_cube_inv]
  simp only [mul_assoc,mul_left_comm,mul_comm]

theorem move3 (b j z) :
    P.move (s.e 3) (s.view b j z) = s.view (!b) j z := by
  simp [Frame.move,view,s.fourth,s.dir3]

end Standard

namespace Residue
variable (u : Residue s) (p q : E)

def wt (b : Bool) (j : ℕ) (z : E) (i : Fin 5) :=
  rt (u.project p q (P.entry (s.view b j z) i))

theorem plain (j z i) : u.wt p q false j z i =
    rt (proj p q j (u.pair (P.shift i)).1 (u.pair (P.shift i)).2) := by
  simp [wt,P.entry_def,Standard.view,project_view]

theorem back (j z i) : u.wt p q true j z i =
    rt (proj p q j (u.pair (P.shift i)).2 (u.pair (P.shift i)).1) := by
  simp [wt,P.entry_def,Standard.view,project_view,refl]

theorem wt0 (b j z) : u.wt p q b j z (s.e 0) = 1 := by
  simp [wt,P.entry_def,s.start]

theorem wt1 (b j z) : u.wt p q b j z (s.e 1) = 1 := by
  simp [wt,P.entry_def,s.next]

end Residue
end Hepta.X42
