module

public import Poly.BoardsKey

@[expose] public section

/-! Finite certificates for the five-cell construction in
`octagon/sector/README.md`. The first 24 and last 21 rows are the two
tables of `octagon/sector/boards.json`. All indexing assertions, including
the inverse table, are checked inside the Lean kernel. -/

namespace Poly.Boards

abbrev Key.Good (q : Key) : Prop := q.Fits 15

/-- A row of the certificate, with four signed steps. -/
structure Block where
  upper : Bool
  i : ℤ
  j : ℤ
  u : ℤ
  v : ℤ
  h : ℤ
  t : ℤ

abbrev GroupId := Fin 45
abbrev Role := Fin 5
abbrev Arm := Fin 6

/-- Roles 0,1,2,3,4 stand for p,q,W,X,Y. -/
def Block.key (B : Block) : Role → Key
  | 0 => ⟨B.upper, B.i, B.j⟩
  | 1 => ⟨B.upper, B.i+B.u, B.j+B.v⟩
  | 2 => ⟨B.upper, B.i+B.u, B.j⟩
  | 3 => ⟨B.upper, B.i+B.u+B.h, B.j+B.v⟩
  | _ => ⟨B.upper, B.i, B.j+B.t⟩

@[simp] theorem Block.key_upper (B : Block) (r : Role) :
    (B.key r).upper = B.upper := by fin_cases r <;> rfl

/-- Each group supplies six prototype triangles. The first four moves
are horizontal in the original sector, the last two follow the second ray. -/
def Block.step (B : Block) : Arm → ℤ
  | 0 => -B.u
  | 1 => -B.h
  | 2 => -B.t
  | 3 => B.v
  | 4 => -B.t
  | _ => -B.h

def table : Array Block := #[
  ⟨false, 0, 1, 1, -1, -1, 1⟩,
  ⟨false, 0, 5, 1, -1, -1, 1⟩,
  ⟨false, 0, 8, 1, 1, -1, -1⟩,
  ⟨false, 0, 11, 1, -1, 1, -1⟩,
  ⟨false, 0, 13, 1, -1, -1, 1⟩,
  ⟨false, 2, 2, -1, 1, -1, 1⟩,
  ⟨false, 2, 7, -1, -1, 1, 1⟩,
  ⟨false, 2, 11, 1, -1, 1, 1⟩,
  ⟨false, 3, 1, -1, -1, 1, 1⟩,
  ⟨false, 3, 4, -1, 1, 1, -1⟩,
  ⟨false, 3, 6, 1, -1, 1, 1⟩,
  ⟨false, 4, 1, 1, -1, 1, -1⟩,
  ⟨false, 4, 3, 1, -1, -1, 1⟩,
  ⟨false, 4, 8, -1, 1, -1, -1⟩,
  ⟨false, 5, 6, 1, -1, 1, 1⟩,
  ⟨false, 6, 1, 1, 1, 1, 1⟩,
  ⟨false, 6, 8, -1, 1, -1, -1⟩,
  ⟨false, 7, 3, -1, 1, -1, 1⟩,
  ⟨false, 7, 6, 1, -1, 1, 1⟩,
  ⟨false, 8, 3, 1, 1, 1, 1⟩,
  ⟨false, 9, 1, -1, -1, -1, -1⟩,
  ⟨false, 10, 1, 1, -1, 1, -1⟩,
  ⟨false, 11, 3, -1, -1, -1, -1⟩,
  ⟨false, 12, 1, 1, -1, 1, 1⟩,
  ⟨true, 0, 2, 1, 1, -1, -1⟩,
  ⟨true, 0, 5, 1, -1, -1, 1⟩,
  ⟨true, 0, 9, 1, 1, -1, -1⟩,
  ⟨true, 0, 12, 1, -1, -1, 1⟩,
  ⟨true, 2, 1, -1, -1, -1, 1⟩,
  ⟨true, 2, 6, -1, 1, -1, -1⟩,
  ⟨true, 2, 10, 1, -1, -1, 1⟩,
  ⟨true, 3, 3, -1, 1, 1, -1⟩,
  ⟨true, 3, 7, -1, 1, -1, 1⟩,
  ⟨true, 4, 1, -1, -1, -1, 1⟩,
  ⟨true, 4, 6, -1, -1, 1, 1⟩,
  ⟨true, 4, 8, 1, -1, 1, 1⟩,
  ⟨true, 5, 3, -1, 1, 1, -1⟩,
  ⟨true, 6, 1, -1, -1, -1, -1⟩,
  ⟨true, 6, 5, -1, 1, 1, -1⟩,
  ⟨true, 7, 3, -1, -1, 1, 1⟩,
  ⟨true, 7, 5, 1, -1, 1, 1⟩,
  ⟨true, 8, 1, -1, -1, 1, 1⟩,
  ⟨true, 9, 1, 1, -1, 1, -1⟩,
  ⟨true, 10, 2, -1, 1, -1, 1⟩,
  ⟨true, 11, 1, 1, -1, 1, 1⟩]

def block (i : GroupId) : Block :=
  table.getD i.val ⟨false, 0, 0, 0, 0, 0, 0⟩

/-- This untrusted inverse speeds up both directions of checking. -/
def inverse : Array (GroupId × Role) := #[
  (0, 3), (0, 0), (0, 1), (0, 4), (0, 2), (8, 1), (5, 3), (5, 2),
  (8, 2), (8, 3), (1, 3), (5, 1), (5, 0), (8, 0), (11, 4), (1, 0),
  (1, 1), (5, 4), (8, 4), (11, 0), (11, 1), (1, 4), (1, 2), (9, 2),
  (9, 4), (12, 3), (11, 2), (11, 3), (2, 4), (6, 1), (9, 1), (9, 0),
  (12, 0), (12, 1), (15, 0), (20, 3), (2, 0), (6, 2), (6, 3), (9, 3),
  (12, 4), (12, 2), (15, 4), (15, 2), (20, 1), (2, 3), (2, 2), (6, 0),
  (10, 0), (10, 1), (17, 3), (17, 2), (15, 1), (20, 2), (20, 4), (3, 4),
  (2, 1), (6, 4), (10, 4), (10, 2), (10, 3), (17, 1), (17, 0), (15, 3),
  (20, 0), (21, 4), (3, 0), (3, 1), (13, 3), (13, 2), (13, 4), (14, 0),
  (14, 1), (17, 4), (19, 0), (22, 3), (21, 0), (21, 1), (4, 3), (3, 2),
  (3, 3), (13, 1), (13, 0), (14, 4), (14, 2), (14, 3), (19, 4), (19, 2),
  (22, 1), (21, 2), (21, 3), (4, 0), (4, 1), (7, 0), (7, 1), (16, 3),
  (16, 2), (16, 4), (18, 0), (18, 1), (19, 1), (22, 2), (22, 4), (23, 0),
  (23, 1), (4, 4), (4, 2), (7, 4), (7, 2), (7, 3), (16, 1), (16, 0),
  (18, 4), (18, 2), (18, 3), (19, 3), (22, 0), (23, 4), (23, 2), (23, 3),
  (28, 3), (24, 4), (28, 1), (24, 0), (28, 2), (33, 3), (24, 3), (24, 2),
  (28, 0), (33, 1), (25, 3), (24, 1), (28, 4), (33, 2), (37, 3), (25, 0),
  (25, 1), (31, 2), (31, 4), (33, 0), (37, 1), (25, 4), (25, 2), (31, 1),
  (31, 0), (33, 4), (37, 2), (37, 4), (29, 3), (29, 2), (29, 4), (31, 3),
  (36, 2), (36, 4), (37, 0), (41, 1), (26, 4), (29, 1), (29, 0), (34, 1),
  (36, 1), (36, 0), (39, 1), (41, 2), (41, 3), (26, 0), (32, 3), (32, 2),
  (34, 2), (34, 3), (36, 3), (39, 2), (39, 3), (41, 0), (42, 4), (26, 3),
  (26, 2), (32, 1), (32, 0), (34, 0), (38, 2), (38, 4), (39, 0), (41, 4),
  (42, 0), (42, 1), (27, 3), (26, 1), (30, 3), (32, 4), (34, 4), (38, 1),
  (38, 0), (39, 4), (43, 3), (43, 2), (42, 2), (42, 3), (27, 0), (27, 1),
  (30, 0), (30, 1), (35, 0), (35, 1), (38, 3), (40, 0), (40, 1), (43, 1),
  (43, 0), (44, 0), (44, 1), (27, 4), (27, 2), (30, 4), (30, 2), (35, 4),
  (35, 2), (35, 3), (40, 4), (40, 2), (40, 3), (43, 4), (44, 4), (44, 2),
  (44, 3)]

def lookup (q : Key) : GroupId × Role :=
  inverse.getD (q.index 15) (0, 0)

private theorem verify_steps : ∀ g : GroupId, ∀ j : Arm,
    (block g).step j = 1 ∨ (block g).step j = -1 := by decide +kernel

theorem step_sign (g : GroupId) (j : Arm) :
    (block g).step j = 1 ∨ (block g).step j = -1 := verify_steps g j

private theorem verify_entries : ∀ g : GroupId, ∀ r : Role,
    ((block g).key r).Good ∧ lookup ((block g).key r) = (g, r) := by decide +kernel

private theorem verify_board : ∀ (b : Bool) (i j : Fin 15),
    let q : Key := ⟨b, i.val, j.val⟩
    q.Good → (block (lookup q).1).key (lookup q).2 = q := by decide +kernel

theorem packed : Packed 15 (fun g => (block g).key) :=
  Packed.ofInverse lookup verify_entries verify_board

/-- Exactly one occurrence of every legal cell of either board. -/
theorem pack_exact (q : Key) : q.Good ↔
    ∃! p : GroupId × Role, (block p.1).key p.2 = q :=
  packed.exact_cover q

end Poly.Boards
