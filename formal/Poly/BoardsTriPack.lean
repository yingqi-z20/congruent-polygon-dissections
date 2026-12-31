module

public import Poly.BoardsKey

@[expose] public section

/-! Three-cell boards for the two constructions of 4454aa, cited by
`even6/sector/README.md`. Mathematical source:
https://github.com/4454aa/even-sided-regular-polygons-in-eight/blob/58164fb0e1e9445e7ec496ec8349800b1ea84c4a/proof/sector3.md

The two small L-tromino tilings below were generated independently.
They need not agree with the particular tables in the source. -/

namespace Poly.TriBoards
open Poly.Boards (Key Packed)

abbrev GroupId := Fin 27
abbrev Role := Fin 3
abbrev Slot := Role × Bool
abbrev Label := GroupId × Slot

structure Block where
  upper : Bool
  i : ℤ
  j : ℤ
  e : ℤ
  f : ℤ

/-- The roles are 0 for the corner C, 1 for X, 2 for Y. -/
def Block.key (B : Block) : Role → Key
  | 0 => ⟨B.upper, B.i, B.j⟩
  | 1 => ⟨B.upper, B.i+B.e, B.j⟩
  | _ => ⟨B.upper, B.i, B.j+B.f⟩

/-- The two arms of each group contribute X and the mirror of Y.
The step is measured from the arm back to the center. -/
def Block.step (B : Block) (s : Bool) : ℤ := if s then -B.f else -B.e

def table : Array Block := #[
  ⟨false, 0, 2, 1, -1⟩,
  ⟨false, 0, 4, 1, -1⟩,
  ⟨false, 0, 6, 1, -1⟩,
  ⟨false, 0, 7, 1, 1⟩,
  ⟨false, 1, 0, -1, 1⟩,
  ⟨false, 2, 2, 1, -1⟩,
  ⟨false, 2, 3, -1, 1⟩,
  ⟨false, 2, 5, -1, 1⟩,
  ⟨false, 3, 0, -1, 1⟩,
  ⟨false, 3, 4, 1, 1⟩,
  ⟨false, 4, 1, 1, -1⟩,
  ⟨false, 4, 3, -1, -1⟩,
  ⟨false, 5, 2, 1, 1⟩,
  ⟨false, 6, 0, -1, 1⟩,
  ⟨false, 7, 0, 1, 1⟩,
  ⟨true, 0, 2, 1, -1⟩,
  ⟨true, 0, 5, 1, -1⟩,
  ⟨true, 0, 6, 1, 1⟩,
  ⟨true, 1, 0, -1, 1⟩,
  ⟨true, 1, 3, -1, 1⟩,
  ⟨true, 2, 0, 1, 1⟩,
  ⟨true, 2, 3, 1, -1⟩,
  ⟨true, 2, 4, 1, 1⟩,
  ⟨true, 3, 1, 1, 1⟩,
  ⟨true, 4, 2, 1, 1⟩,
  ⟨true, 5, 0, -1, 1⟩,
  ⟨true, 6, 0, 1, 1⟩]

def block (g : GroupId) : Block := table.getD g.val ⟨false, 0, 0, 0, 0⟩

def inverse : Array (GroupId × Role) := #[
  (4, 1), (0, 2), (4, 0), (0, 0), (4, 2), (8, 1), (1, 2), (0, 1), (5, 2),
  (8, 0), (1, 0), (6, 1), (5, 0), (8, 2), (10, 2), (2, 2), (1, 1), (6, 0),
  (5, 1), (10, 0), (13, 1), (2, 0), (7, 1), (6, 2), (11, 1), (11, 2), (10, 1),
  (13, 0), (3, 0), (2, 1), (7, 0), (9, 0), (11, 0), (12, 0), (13, 2), (14, 0),
  (3, 2), (3, 1), (7, 2), (9, 2), (9, 1), (12, 2), (12, 1), (14, 2), (14, 1),
  (18, 1), (15, 2), (18, 0), (15, 0), (18, 2), (20, 0), (19, 1), (15, 1), (20, 2),
  (20, 1), (16, 2), (19, 0), (21, 2), (23, 0), (25, 1), (16, 0), (19, 2), (21, 0),
  (23, 2), (23, 1), (25, 0), (17, 0), (16, 1), (22, 0), (21, 1), (24, 0), (25, 2),
  (26, 0), (17, 2), (17, 1), (22, 2), (22, 1), (24, 2), (24, 1), (26, 2), (26, 1)]

def lookup (q : Key) : GroupId × Role := inverse.getD (q.index 9) (0, 0)

private theorem verify_steps : ∀ g : GroupId, ∀ s : Bool,
    (block g).step s = 1 ∨ (block g).step s = -1 := by decide +kernel

theorem step_sign (g : GroupId) (s : Bool) :
    (block g).step s = 1 ∨ (block g).step s = -1 := verify_steps g s

private theorem verify_entries : ∀ g : GroupId, ∀ r : Role,
    ((block g).key r).Fits 9 ∧ lookup ((block g).key r) = (g, r) := by decide +kernel

private theorem verify_board : ∀ (b : Bool) (i j : Fin 9),
    let q : Key := ⟨b, i.val, j.val⟩
    q.Fits 9 → (block (lookup q).1).key (lookup q).2 = q := by decide +kernel

theorem packed : Packed 9 (fun g => (block g).key) :=
  Packed.ofInverse lookup verify_entries verify_board

theorem pack_exact (q : Key) : q.Fits 9 ↔
    ∃! p : GroupId × Role, (block p.1).key p.2 = q :=
  packed.exact_cover q

end Poly.TriBoards
