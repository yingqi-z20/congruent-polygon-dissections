module

public import Poly.SectorModel
public import Poly.SectorLiftArea

@[expose] public section

/-! Common encoding of the five cases in sections 3 and 5 of
`even6/sector/README.md`. The action table records each opposite
pair twice, once in either order. -/
namespace Poly.Lift.Restrict

abbrev Ray := ℝ × Bool
abbrev RealActor := Bool × Ray

structure Table where
  w : ℝ
  ray : ℕ → Finset Ray

noncomputable section
open scoped Classical

def Table.state (S : Table) (d j : ℕ) : Finset RealActor :=
  (S.ray j).image (Prod.mk false) ∪ (S.ray (j+d)).image (Prod.mk true)

/-- A normalized table, possibly exchanging the two signs or the
two orientations simultaneously on the entire prototype. -/
def table {ι : Type*} [Fintype ι] (d : ℕ) (A : ι → Move) (lo hi : ℝ)
    (sign orient : Bool) : Table where
  w := hi - lo
  ray j := (Finset.univ.filter fun i =>
    (A i).turn + (if sign then d else 0) ≡ j [MOD 2*d]).image fun i =>
    (if sign then hi - (A i).shift else (A i).shift - lo, (A i).flip ^^ orient)

def Table.num (S : Table) (d j : ℕ) (b : Bool) : ℕ :=
  ((S.state d j).filter fun a => a.2.2 = b).card

end

inductive Kind where
  | A | B | C | D | D5 | E
  deriving DecidableEq, Repr

def Kind.w : Kind → ℕ
  | .A | .B => 1
  | .C => 2
  | .D | .E => 3
  | .D5 => 5

/-- Opposite radius bit, normalized shift, conjugation bit. -/
abbrev Actor := Bool × ℕ × Bool
abbrev State := List Actor
abbrev Field := ℕ → State

def count (U : State) (b : Bool) : ℕ := (U.filter fun a => a.2.2 == b).length

def line (U V : State) : ℕ × ℕ :=
  (count U false + count V true, count U true + count V false)

def areaEq (r α : ℝ) (p : ℕ × ℕ) : Prop :=
  (p.2 : ℝ) + α * ((p.1 : ℝ) - p.2) = 2*r

structure Parameter (D : Field) (r α : ℝ) : Prop where
  lo : 1 < r
  hi : r < 2
  ne3 : 2*r ≠ 3
  ne5 : 3*r ≠ 5
  pos : 0 < α
  half : α ≤ 1/2
  eqn : ∀ j, areaEq r α (line (D j) (D (j+1)))
  diff : ∃ i j, line (D i) (D (i+1)) ≠ line (D j) (D (j+1))

def Extra (K : Kind) (r : ℝ) : Prop :=
  K = .A → ∃ a b : ℕ, a ≤ 1 ∧ 1 ≤ b ∧ b ≤ 8 ∧ (a:ℝ) + (r-1)*b = 2

abbrev Var := ℕ × ℕ × Bool × Bool × Bool

def probes (w : ℕ) (corner : Bool) : List (ℕ × ℕ) :=
  if corner then [(0,0),(1,0),(w-1,0),(w,0),(w,1),(w,w-1),(w,w)]
  else [(0,0),(1,0),(0,1)]

def source (w : ℕ) (corner : Bool) (p : ℕ × ℕ) (side f q : Bool)
    (a : Actor) : Option Var :=
  let ν := side ^^ a.1
  let μ := a.2.2 ^^ q
  let g := f ^^ q
  let h := if ν then w - a.2.1 else a.2.1
  let i := if g then p.1 else if corner then p.1 + h else p.1 - h
  let j := if g then p.2 - h else p.2
  if (if g then h ≤ p.2 else corner = true ∨ h ≤ p.1) ∧
      (corner = true → j + w ≤ i) then some (i,j,g,ν,μ) else none

def inputs (w : ℕ) (corner : Bool) (p : ℕ × ℕ) (side f : Bool) (U V : State) :
    List Var :=
  U.filterMap (source w corner p side f false) ++
    V.filterMap (source w corner p side f true)

def Fits (K : Kind) (D : Field) : Prop :=
  ∀ c : Bool, ∃ x : Var → Bool, ∀ j : ℕ, ∀ p ∈ probes K.w c, ∀ side f : Bool,
    ((inputs K.w c p side f (D j) (D (j+1))).filter x).length = 1

def firstA : State := [(false,0,false),(true,0,false)]
def lastA : State := [(false,0,true),(true,0,true)]
def middleA (a b : Bool) : State :=
  [(false,0,a),(true,0,b),(false,1,!b),(true,1,!a)]

def Survives (K : Kind) (D : Field) : Prop :=
  K = .A ∧ ∃ a b : Bool, ∃ i j k : ℕ,
    D i = firstA ∧ D (i+1) = middleA a b ∧
    D j = middleA a b ∧ D (j+1) = lastA ∧
    D k = lastA ∧ D (k+1) = firstA

end Poly.Lift.Restrict

namespace Poly.Lift.Restrict

def bits : List Bool := [false,true]

def both0 (a b : Bool) : State := [(false,0,a),(true,0,b)]

def opt (u a : Bool) : State := if a then [(u,1,true)] else []

def addW (u a b : Bool) : State :=
  (if a then [(u,1,false)] else []) ++ opt u b

def base0 : List State := bits.flatMap fun a => bits.map fun b => both0 a b

def states : Kind → List State
  | .A => base0.flatMap fun U =>
      bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c => bits.map fun d =>
        U ++ addW false a b ++ addW true c d
  | .B => base0 ++ (bits.flatMap fun j => bits.map fun a =>
        [(j,0,a),(j,1,false),(j,1,true)]) ++
      [[(false,1,false),(false,1,true),(true,1,false),(true,1,true)]]
  | .C => base0 ++ (bits.flatMap fun j => bits.flatMap fun a => bits.flatMap fun b =>
      bits.map fun c => [(false,2,a),(true,2,b),(j,1,c)])
  | K@.D | K@.D5 => base0 ++ (bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c =>
      bits.map fun e => [(false,K.w,a),(true,K.w,b),(false,K.w-1,c),(true,K.w-1,e)])
  | .E => (bits.flatMap fun j => bits.flatMap fun a => bits.flatMap fun b =>
      bits.map fun c => [(j,0,a),(j,3,b),(!j,2,c)]) ++
    (bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c =>
      bits.map fun e => [(false,0,a),(true,0,b),(false,1,c),(true,1,e)])

end Poly.Lift.Restrict
