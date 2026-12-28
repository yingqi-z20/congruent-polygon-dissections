module
public import Hepta.Signature42

/-! Reordering only within one of the two orientations, and replacing the
chosen generator by a primitive power. Actual isometries are not changed. -/

@[expose] public section
namespace Hepta.Q42

def catalog (f : Bool) : List Word :=
  if f then [⟨1,7,14⟩,
    ⟨1,7,35⟩,
    ⟨1,8,15⟩,
    ⟨1,14,22⟩,
    ⟨1,14,28⟩,
    ⟨1,15,21⟩,
    ⟨2,9,16⟩,
    ⟨2,14,28⟩]
  else [⟨1,13,3⟩,
    ⟨1,14,6⟩,
    ⟨1,15,8⟩,
    ⟨1,21,14⟩,
    ⟨2,14,5⟩,
    ⟨2,16,9⟩,
    ⟨3,21,14⟩]

def Word.listed (w : Word) (f : Bool) : Bool :=
  (catalog f).any (fun v => w.a == v.a && w.b == v.b && w.c == v.c)

structure Order where
  i : Fin 5
  j : Fin 5
  k : Fin 5
  u : Fin 5
  v : Fin 5

def orders (f : Bool) : List Order :=
  if f then [⟨0,1,2,3,4⟩,
    ⟨0,1,4,3,2⟩,
    ⟨0,2,1,3,4⟩,
    ⟨0,2,4,3,1⟩,
    ⟨0,4,1,3,2⟩,
    ⟨0,4,2,3,1⟩,
    ⟨1,0,2,3,4⟩,
    ⟨1,0,4,3,2⟩,
    ⟨1,2,0,3,4⟩,
    ⟨1,2,4,3,0⟩,
    ⟨1,4,0,3,2⟩,
    ⟨1,4,2,3,0⟩,
    ⟨2,0,1,3,4⟩,
    ⟨2,0,4,3,1⟩,
    ⟨2,1,0,3,4⟩,
    ⟨2,1,4,3,0⟩,
    ⟨2,4,0,3,1⟩,
    ⟨2,4,1,3,0⟩,
    ⟨4,0,1,3,2⟩,
    ⟨4,0,2,3,1⟩,
    ⟨4,1,0,3,2⟩,
    ⟨4,1,2,3,0⟩,
    ⟨4,2,0,3,1⟩,
    ⟨4,2,1,3,0⟩]
  else [⟨0,1,2,3,4⟩,
    ⟨0,1,2,4,3⟩,
    ⟨0,2,1,3,4⟩,
    ⟨0,2,1,4,3⟩,
    ⟨1,0,2,3,4⟩,
    ⟨1,0,2,4,3⟩,
    ⟨1,2,0,3,4⟩,
    ⟨1,2,0,4,3⟩,
    ⟨2,0,1,3,4⟩,
    ⟨2,0,1,4,3⟩,
    ⟨2,1,0,3,4⟩,
    ⟨2,1,0,4,3⟩]

def multipliers : List (ℕ × ℕ) := [(1,1),(5,17),(11,23),(13,13),(17,5),(19,31),(23,11),(25,37),(29,29),(31,19),(37,25),(41,41)]

def Word.read (w : Word) (x : Fin 5) : ℕ :=
  if x.val == 1 then w.a else if x.val == 2 then w.b else if x.val == 4 then w.c else 0

def between (k a b : ℕ) := (k*(a+42-b))%42

def change (w : Word) (f : Bool) (o : Order) (h : ℕ) : Word :=
  let base := w.read o.i
  ⟨between h (w.read o.j) base, between h (w.read o.k) base,
    between h (w.read o.v) (if f then base else w.read o.u)⟩

def Word.found (w : Word) (f : Bool) : Bool :=
  (orders f).any fun o => multipliers.any fun t => (change w f o t.1).listed f

def test (a b c : ℕ) : Bool :=
  let w : Word := ⟨a,b,c⟩
  (!w.ready false || w.found false) && (!w.ready true || w.found true)

def each42 (p : ℕ → Bool) : Bool := (List.range 42).all p

def batch (a b : ℕ) := each42 (test a b)

theorem extract42 {p : ℕ → Bool} (h : each42 p = true) {a} (ha : a < 42) : p a = true :=
  List.all_eq_true.mp h a (List.mem_range.mpr ha)

end Hepta.Q42
