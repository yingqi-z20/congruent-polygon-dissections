module

public import Poly.HexPacking

@[expose] public section

/-!
# The regular hexagon in any positive even number of parts

F. Kuyanov, Kvantik 2025, no. 5, p. 9, Fig. 5. We use the three-rhombus
description in the dtq1997 atlas. In a basis at 60 degrees the two rows
of the first strip form a parallelogram. The last row takes just one
triangle of every small rhombus in the third sector. Reflection interchanges
the two halves of these rhombi. All coordinates below are exact.
-/

namespace Poly.HexEven
open HexGrid HexPacking
variable {m : ℕ}

def tile (u : Fin 3 × Fin m) : Site :=
  let j : ℤ := u.2.val
  ![(-2, 3*j+1), (-1, 3*j+2), (3*j+1, -3*j-2)] u.1

def pose (u : Bool × Fin m) : Pose :=
  let i : ℤ := u.2.val
  if u.1 then ⟨3, i, -i⟩ else ⟨0, -i, 0⟩

theorem legal (u : Fin 3 × Fin m) : valid (tile u) := by
  obtain ⟨a,j⟩ := u
  fin_cases a <;> simp [valid, tile]
  omega

theorem inside (u : (Bool × Fin m) × (Fin 3 × Fin m)) :
    board m (site tile pose u) := by
  obtain ⟨⟨b,i⟩,a,j⟩ := u
  cases b <;> fin_cases a <;> simp [board, valid, site, act, tile, lin, pose, abs_lt] <;> omega

set_option maxHeartbeats 1000000 in
theorem injective : Function.Injective (site (@tile m) (@pose m)) := by
  rintro ⟨⟨b,i⟩,a,j⟩ ⟨⟨b',i'⟩,a',j'⟩ h
  cases b <;> cases b' <;> fin_cases a <;> fin_cases a' <;>
    simp [site, act, tile, lin, pose] at h ⊢ <;> omega

theorem fits (m : ℕ) : Fits m (@tile m) (@pose m) :=
  ⟨legal, inside, injective⟩

end Poly.HexEven

namespace Poly

theorem hexagon_even {m : ℕ} (hm : 0 < m) : Splits 6 (2*m) :=
  (HexEven.fits m).splits hm (by simp) (by simp; ring)

theorem hexagon_even_admits {m : ℕ} (hm : 0 < m) : Admits 6 (2*m) :=
  (splits_iff_admits (by decide)).mp (hexagon_even hm)

end Poly
