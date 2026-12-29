module
public import Hepta.BowCode

@[expose] public section
namespace Hepta.Bow


def Box.trim (w : Box) (g : Job) : Box :=
  if g.special then w else
    let s := fixed (2*g.m)
    let l := max w.lo.d w.minR
    let h := min w.hi.d (s-w.minQ)
    ⟨⟨l, max w.lo.r (-h), max w.lo.q (l-s)⟩,
     ⟨h, min w.hi.r h, min w.hi.q (s-l)⟩⟩

def Box.dead (w : Box) : Bool := w.hi.d<w.lo.d || w.hi.r<w.lo.r || w.hi.q<w.lo.q

def Box.limit (w : Box) (g : Job) : ℕ :=
  if !g.special && -(fixed 2)<w.lo.q && w.hi.q<fixed 2 then 0x8000 else 0

def Job.start (g : Job) : Box :=
  if g.special then
    ⟨⟨-(9*(Dial.scale/28)),fixed 7,-Dial.scale⟩,⟨fixed (-4),fixed 7,Dial.scale⟩⟩
  else
    ⟨⟨2*(Dial.scale/21),-(Dial.scale/4),-(fixed 4)⟩,⟨Dial.scale/4,Dial.scale/4,fixed 4⟩⟩

def Triple.get (u : Triple) (j : ℕ) := if j=0 then u.d else if j=1 then u.r else u.q

def Triple.set (u : Triple) (j : ℕ) (s : ℤ) :=
  if j=0 then {u with d:=s} else if j=1 then {u with r:=s} else {u with q:=s}

def Box.mid (w : Box) (j : ℕ) := (w.lo.get j+w.hi.get j)/2
def Box.left (w : Box) (j : ℕ) : Box := ⟨w.lo,w.hi.set j (w.mid j)⟩
def Box.right (w : Box) (j : ℕ) : Box := ⟨w.lo.set j (w.mid j),w.hi⟩

abbrev ListSum := List (Aim × ℕ)

def sum (g : Job) (w : Box) : ListSum → Plane
  | [] => Plane.zero
  | (a,n)::t => ((a.plane g w).times n).add (sum g w t)

def mask (g : Job) : ListSum → ℕ
  | [] => 0xffff
  | (a,_)::t => a.mask g &&& mask g t

def drop (g : Job) (w : Box) (s : ListSum) : ℕ :=
  if (sum g w s).reject then mask g s else 0

def union (g : Job) (w : Box) : List ListSum → ℕ
  | [] => w.limit g
  | s::t => drop g w s ||| union g w t

inductive Plan where
  | leaf (l : List ListSum)
  | fork (j : ℕ) (l r : Plan)

def Plan.check (g : Job) : Plan → Box → Bool
  | .leaf l,w => let u := w.trim g
                 u.dead || (union g u l == 0xffff)
  | .fork j l r,w => let u := w.trim g
                     l.check g (u.left j) && r.check g (u.right j)

def Sealed (g : Job) (w : Box) := ∃ p : Plan, p.check g w
def Closed (g : Job) := Sealed g g.start

end Hepta.Bow

