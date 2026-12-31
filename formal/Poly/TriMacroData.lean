module

public import Poly.TriBoard

@[expose] public section

/-! The order-48 certificate in `triangle_more/result/double/rows.txt`.
Each A or B gives a horizontal pair of rhombi. The second component of
its label rotates that pair through zero, one or two thirds of a turn.
In TriBoard the second axis points down, so no sign change is needed
when rotating the gap vector. -/
namespace Poly.TriBoard.Macro

abbrev Pair := Fin 188 × Fin 3
abbrev Label := Fin 48 ⊕ Pair × Bool × Bool

def A (i j : ℤ) : Point × Fin 3 := ((i,j),0)
def B (i j : ℤ) : Point × Fin 3 := ((i,j),1)

def rows : Array (Point × Fin 3) := #[
  A 0 0, A 1 0, A 2 0, A 3 0, A 8 0, A 9 0, B 11 0, B 16 0, B 17 0, B 18 0, B 19 0, B 24 0, B 25 0, B 27 0, B 32 0, B 33 0, B 34 0, B 35 0, B 40 0, B 41 0, B 42 0,
  A 1 1, A 3 1, A 4 1, B 13 1, B 14 1, B 15 1, B 16 1, B 21 1, B 22 1, B 23 1, B 24 1, B 29 1, B 30 1, B 31 1, B 36 1, B 37 1, B 39 1,
  A 1 2, A 3 2, A 4 2, A 6 2, A 13 2, A 14 2, A 15 2, A 16 2, A 21 2, A 22 2, A 23 2, A 24 2, B 30 2, B 31 2, B 32 2, B 37 2, B 39 2, B 40 2,
  A 2 3, A 3 3, A 4 3, A 5 3, A 10 3, A 11 3, A 16 3, A 17 3, A 18 3, A 19 3, A 24 3, A 25 3, A 26 3, A 27 3, B 33 3, B 34 3, B 35 3, B 36 3,
  A 0 4, A 1 4, B 7 4, A 8 4, A 9 4, B 15 4, B 21 4, B 23 4, B 24 4, B 31 4, B 32 4, B 33 4, B 34 4,
  B 13 5, B 15 5, B 18 5, B 20 5, B 25 5, B 26 5, B 32 5, B 33 5,
  A 10 6, A 17 6, A 18 6, A 19 6, A 20 6, B 28 6, B 31 6, B 36 6,
  A 2 7, A 5 7, A 10 7, A 11 7, A 20 7, A 21 7, A 22 7, A 23 7, B 29 7, B 30 7,
  A 1 8, B 7 8, B 9 8, B 20 8, A 27 8, A 28 8, A 29 8,
  B 11 9, B 24 9, A 25 9, B 32 9, B 33 9,
  A 10 10, B 16 10, B 32 10,
  A 5 11, A 6 11, B 21 11, B 30 11,
  B 3 12, B 9 12, B 12 12, B 22 12, B 28 12, B 29 12,
  A 4 13, B 11 13, A 21 13, B 24 13, B 27 13,
  A 1 14, A 4 14, A 6 14, B 12 14,
  A 5 15, A 6 15,
  A 8 16, A 9 16, A 10 16, A 11 16, A 22 16,
  A 0 17, A 8 17, A 9 17, A 11 17, B 22 17,
  A 8 18, A 9 18, A 10 18, A 11 18,
  A 5 19, A 10 19, A 11 19,
  B 8 20, B 9 20, B 10 20, B 11 20,
  A 0 21, A 5 21, A 7 21,
  A 7 22, B 10 22,
  A 4 23, A 7 23,
  B 7 24, A 8 24, A 9 24,
  A 6 25,
  B 6 26,
  A 4 27,
  A 5 28,
  A 5 30,
  B 5 31,
  A 1 34,
  B 1 35]

def entry (g : Pair) := rows.getD g.1.val (A 0 0)

def origin (g : Pair) : Point :=
  let (x,y) := (entry g).1
  let z := 47 - x - y
  if g.2 = 0 then (x,y) else if g.2 = 1 then (y,z) else (z,x)

def axis (g : Pair) : Fin 3 := g.2

def kind (g : Pair) : Fin 3 := (entry g).2 - g.2

def base (g : Pair) (b : Bool) : Point :=
  origin g + (if b then (4:ℕ) • vec (axis g) else 0)

def adj : Fin 3 → Point := ![(0,0),(-1,0),(0,-1)]

def reserved : Array Point := #[
  (0,33), (0,37), (2,12), (2,16), (4,25), (4,29), (4,33), (4,37),
  (6,4), (6,8), (6,12), (6,16), (8,21), (8,25), (8,29), (8,33),
  (10,0), (10,4), (10,8), (10,12), (12,21), (12,25), (12,29), (12,33),
  (14,0), (14,4), (14,8), (14,12), (16,25), (16,29), (18,4), (18,8),
  (21,14), (21,18), (25,6), (25,10), (25,14), (25,18), (29,2), (29,6),
  (29,10), (29,14), (33,2), (33,6), (33,10), (33,14), (37,6), (37,10)]

def indexed (i : Fin 48) : Point := reserved.getD i.val 0

def pos : Label → Point × Bool
  | .inl i => (indexed i,false)
  | .inr (g,b,v) => (base g b + (if v then adj (kind g) else 0),v)

theorem legal (g : Pair) :
    kind g = 0 ∧ (axis g = 0 ∨ axis g = 1) ∨
    kind g = 1 ∧ (axis g = 0 ∨ axis g = 2) ∨
    kind g = 2 ∧ (axis g = 1 ∨ axis g = 2) := by
  rcases g with ⟨i,a⟩
  revert i a
  decide +kernel

def matching : Array (Fin 48 × Fin 48) := #[
  (0,6), (1,7), (2,10), (3,11), (4,13), (5,14), (8,17), (9,18),
  (12,20), (15,23), (16,24), (19,27), (21,28), (22,29), (25,30), (26,31),
  (32,36), (33,37), (34,39), (35,40), (38,42), (41,45), (43,46), (44,47),
  (1,0), (3,2), (5,4), (7,6), (9,8), (11,10), (13,12), (15,14),
  (17,16), (19,18), (21,20), (23,22), (25,24), (27,26), (29,28), (31,30),
  (33,32), (35,34), (37,36), (39,38), (41,40), (43,42), (45,44), (47,46),
  (5,0), (6,1), (9,2), (10,3), (12,4), (15,7), (16,8), (19,11),
  (20,13), (21,14), (24,17), (25,18), (28,22), (29,23), (30,26), (31,27),
  (35,32), (36,33), (38,34), (41,37), (42,39), (43,40), (46,44), (47,45)]

def pair (a : Fin 3) (p : Fin 24 × Bool) : Fin 48 :=
  let v := matching.getD (a.val * 24 + p.1.val) (0,0)
  if p.2 then v.2 else v.1

private theorem all_hit : ∀ (a : Fin 3) (i : Fin 48), ∃ j : Fin 24,
    pair a (j,false) = i ∨ pair a (j,true) = i := by decide +kernel

private theorem all_gap : ∀ (a : Fin 3) (j : Fin 24),
    indexed (pair a (j,true)) = indexed (pair a (j,false)) + (4:ℕ) • vec a :=
  by decide +kernel

/-- For each axis the 48 single triangles have a separate perfect matching. -/
theorem singles (a : Fin 3) : ∃ e : Fin 24 × Bool ≃ Fin 48,
    ∀ i, indexed (e (i,true)) = indexed (e (i,false)) + (4:ℕ) • vec a := by
  have hs : Function.Surjective (pair a) := by
    intro i
    obtain ⟨j,h|h⟩ := all_hit a i
    · exact ⟨(j,false),h⟩
    · exact ⟨(j,true),h⟩
  exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨hs,by simp⟩),all_gap a⟩

end Poly.TriBoard.Macro
