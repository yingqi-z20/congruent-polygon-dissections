module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Coordinates for the triangular lattice in `hexagon/squares.zh.md`.
Each site is three times the centroid of a unit triangle. -/

namespace Poly.HexGrid

abbrev Site := ℤ × ℤ

def valid (p : Site) : Prop := p.1 % 3 = p.2 % 3 ∧ p.1 % 3 ≠ 0

def board (s : ℕ) (p : Site) : Prop :=
  valid p ∧ |p.1| < 3 * (s : ℤ) ∧ |p.2| < 3 * (s : ℤ) ∧ |p.1 + p.2| < 3 * (s : ℤ)

/-- Signed permutation of the three coordinates, followed by a lattice translation. -/
structure Pose where
  code : Fin 12
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

/-- The six permutations, in lexicographic order, interleaved with their negatives. -/
def lin (c : Fin 12) (p : Site) : Site :=
  let x := p.1
  let y := p.2
  let z := -x - y
  ![(x,y), (-x,-y), (x,z), (-x,-z), (y,x), (-y,-x),
    (y,z), (-y,-z), (z,x), (-z,-x), (z,y), (-z,-y)] c

def act (m : Pose) (p : Site) : Site :=
  ((lin m.code p).1 + 3 * m.a, (lin m.code p).2 + 3 * m.b)

def prot : Fin 6 → Site := ![(1,1), (1,4), (2,-1), (2,2), (2,5), (4,-2)]

theorem prot_valid (j : Fin 6) : valid (prot j) := by
  fin_cases j <;> unfold valid <;> decide

end Poly.HexGrid
