module

public import Existence.Nine.Sym
public import Existence.Nine.Table
public import Existence.Glue.Recipes
public import Poly.WindingConvex
public import Poly.WindingTileFrame

/-! # Basic objects of the (9,24) proof

`P` is the regular 9-gon with vertices `U^k`, `W = tri 0 1 mid` is a
fundamental triangle of the dihedral action on `P`. We work away
from every line through two distinct points of the countable field
`ℚ(U, I)`. This also removes the verticals used for winding numbers. -/

@[expose] public section
noncomputable section

namespace Existence.Nine
open Poly.Winding Complex DihedralGroup

/-- `v = i cot(2π/9)`. -/
def vv : ℂ := Z6.eval Table.Vz / 18

/-- `c = cos(π/9)`. -/
def cr : ℝ := Real.cos (Real.pi / 9)

/-- The midpoint `(1 + U)/2` of the edge from `1` to `U`. -/
def mid : ℂ := (1 + U) / 2

/-- The source layer: the regular 9-gon. -/
def P : Set ℂ := Hepta.frame 9 1

/-- The fundamental triangle. -/
def Wt : Set ℂ := tri 0 1 mid

/-- Integer indicator. -/
def ind (S : Set ℂ) (x : ℂ) : ℤ := by
  classical exact if x ∈ S then 1 else 0

/-! ## The field `ℚ(U)` and the generic set -/

def Kset : Subfield ℂ := Subfield.closure ({U, I} : Set ℂ)

def D : Set ℂ :=
  {x | ∀ p ∈ Kset, ∀ d ∈ Kset, d ≠ 0 → det d (x - p) ≠ 0}

/-! ## The lattice -/

/-- The translation group `Λ = v Z[U]`. -/
abbrev Γ : AddSubgroup ℂ := Rounding.cyclotomicGroup vv U


def Y : Set ℂ := {x | (∀ k : ℕ, k < 9 → -(2 * cr) ≤ (U^k * x).re) ∧
  ∃ k : ℕ, k < 9 ∧ cr ≤ (U^k * x).re}

def Y0 : Set ℂ := tri (cr:ℂ) 2 (1+U) ∪ tri (cr:ℂ) (1+U) (-(U^5))
def Wminus : Set ℂ := tri 0 (cr:ℂ) (-(U^5))
def W2 : Set ℂ := tri 0 2 (1+U)

def point (x i : ℕ) : ℂ := (Table.wV x i).eval / 18

def mass (x : ℕ) (y : ℂ) : ℤ :=
  ∑ k ∈ Finset.range (Table.wM x - 2), ind (tri (point x 0) (point x (k+1)) (point x (k+2))) y

def ep (x k t : ℕ) (tr : Z6) (y : ℂ) : ℤ :=
  let cl := Table.wCls x k
  Gf (Nat.blt 15 cl) ((Table.unrot (Nat.land cl 15)
    (Z6.add (Table.wV x (Table.endIdx (Table.wM x) k t)) tr)).eval / 18) y

def edges (x : ℕ) (tr : Z6) (y : ℂ) : ℤ :=
  ∑ k ∈ Finset.range (Table.wM x), (ep x k 0 tr y - ep x k 1 tr y)

/-- A sequence of pairs of legal edges, with a bound on the number of pairs. -/
inductive Route : ZMod 3 → ℂ → ZMod 3 → ℂ → ℕ → Prop where
  | refl (s x) : Route s x s x 0
  | step (i j : H) {x y z : ℂ} {s : ZMod 3} {n : ℕ}
    (hx : x ∈ P) (ht : x + gf i vv ∈ Y) (he : x + gf i vv = y + gf j vv) (hy : y ∈ P)
    (rest : Route (j • (0 : ZMod 3)) y s z n) :
    Route (i • (0 : ZMod 3)) x s z (n+1)

end Existence.Nine
