module
public import Hepta.Check28

/-! Cover one point per line in F₇⁶, allowing a second scale on the same line.
The two trials are short-circuited. Both computations are kernel reductions. -/

@[expose] public section
namespace Hepta.Q28

def smallN (a b c d e f : Nat) := Nat.ble (number (badN a b c d e f)) 2

def eitherN (a b c d e f : Nat) : Bool :=
  smallN a b c d e f ||
    smallN (2*a%7) (2*b%7) (2*c%7) (2*d%7) (2*e%7) (2*f%7)

def planeN (a b : Nat) :=
  all7 fun c => all7 fun d => all7 fun e => all7 (eitherN a b c d e)

set_option maxHeartbeats 100000000

private theorem row0 : planeN 1 0 = true := by decide +kernel
private theorem row1 : planeN 1 1 = true := by decide +kernel
private theorem row2 : planeN 1 2 = true := by decide +kernel
private theorem row3 : planeN 1 3 = true := by decide +kernel
private theorem row4 : planeN 1 4 = true := by decide +kernel
private theorem row5 : planeN 1 5 = true := by decide +kernel
private theorem row6 : planeN 1 6 = true := by decide +kernel

theorem checkedA : all7 (planeN 1) = true := by
  rw [all7, row0, row1, row2, row3, row4, row5, row6]
  rfl

theorem checkedB : planeN 0 1 = true := by decide +kernel
theorem checkedC :
    (all7 fun d => all7 fun e => all7 (eitherN 0 0 1 d e)) = true := by decide +kernel
theorem checkedD : (all7 fun e => all7 (eitherN 0 0 0 1 e)) = true := by decide +kernel
theorem checkedE : all7 (eitherN 0 0 0 0 1) = true := by decide +kernel
theorem checkedF : eitherN 0 0 0 0 0 1 = true := by decide +kernel

end Hepta.Q28
