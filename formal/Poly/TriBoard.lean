module

public import Poly.Basic

@[expose] public section

/-! Integer boards in the proof for multiples of three. The two colours of
directions distinguish the parity of the corresponding permutations. -/
namespace Poly.TriBoard
open Set

abbrev Point := ℤ × ℤ

def vec : Fin 3 → Point := ![(1,0),(0,-1),(-1,1)]

def dir (b : Bool) (a : Fin 3) : Point := if b then -vec a else vec a

structure Piece where
  c : Point
  ax : Bool → Fin 3

def Piece.d (p : Piece) (b : Bool) : Point := dir b (p.ax b)

abbrev Spot (m : ℕ) := Option (Bool × Fin m)

variable {m : ℕ} {G : Type} {S : Set Point}

def Piece.loc (p : Piece) : Spot m → Point
  | none => p.c
  | some (b,i) => p.c + (i.val+1) • p.d b

structure Cover (m : ℕ) (S : Set Point) (p : G → Piece) : Prop where
  fits : ∀ g (r : Spot m), (p g).loc r ∈ S
  onto : ∀ x ∈ S, ∃ (g : G) (r : Spot m), (p g).loc r = x
  inj : ∀ {g h : G} {r t : Spot m}, (p g).loc r = (p h).loc t → g = h ∧ r = t

def Tiled (m : ℕ) (S : Set Point) : Prop :=
  ∃ (G : Type) (_ : Fintype G) (p : G → Piece), Cover m S p

def board (N : ℕ) (b : Bool) : Set Point :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 < if b then (N : ℤ) - 1 else (N : ℤ)}

/-- Both arms of each piece occur once among all the pairs. -/
def Paired (s : ℕ) (p : G → Piece) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (e : I × Bool ≃ G × Bool),
    ∀ i, let x := e (i,false)
         let y := e (i,true)
         y.2 = x.2 ∧ (p y.1).ax y.2 = (p x.1).ax x.2 ∧
           (p y.1).c = (p x.1).c + s • (p x.1).d x.2

def Doubled (m s : ℕ) (S : Set Point) : Prop :=
  ∃ (G : Type) (_ : Fintype G) (p : G → Piece), Cover m S p ∧ Paired s p

def band (H b : ℕ) : Set Point :=
  {p | 0 ≤ p.2 ∧ p.2 < (H:ℤ) ∧ 0 ≤ p.1 ∧ p.1 < (b:ℤ)+H-p.2}

end Poly.TriBoard
