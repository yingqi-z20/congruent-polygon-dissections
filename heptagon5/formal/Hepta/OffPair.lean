module
public import Hepta.OffMix

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ}


/-- The two extreme rays suggested by the corner inequalities. The search
    can fail freely. Only a fresh check on the combined enclosure is trusted. -/
structure Rays where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Rays
def push (s : Rays) (x y : ℤ) : Rays :=
  if y≤0 then
    if x*s.a < -y*s.b then ⟨-y,x,s.c,s.d⟩ else s
  else if x≤0 ∧ y*s.d < -x*s.c then ⟨s.a,s.b,y,-x⟩ else s

def last (s : Rays) (x y a b : ℤ) :=
  (s.push (x-a) (y-b)).push (x+a) (y+b)

def corners (s : Rays) (x y a b c d : ℤ) :=
  (s.last (x-c) (y-d) a b).last (x+c) (y+d) a b

def more (s : Rays) (x y a b c d p q : ℤ) :=
  (s.corners (x-p) (y-q) a b c d).corners (x+p) (y+q) a b c d

def atMid (w : Crate) (f : Form) :=
  (f.a-f.err)*scale + w.c.m*f.c + w.x.m*f.x + w.y.m*f.y + w.e.m*f.e

def extend (s : Rays) (w : Crate) (f g : Form) (u v : ℤ) :=
  let t := Segment.factor
  let x := atMid w f*t-u
  let y := atMid w g*t-v
  let a := w.c.r*f.c*t
  let b := w.c.r*g.c*t
  let c := w.x.r*f.x*t
  let d := w.x.r*g.x*t
  let p := w.y.r*f.y*t
  let q := w.y.r*g.y*t
  let h := w.e.r*f.e*t
  let k := w.e.r*g.e*t
  (s.more (x-h) (y-k) a b c d p q).more (x+h) (y+k) a b c d p q
end Rays

namespace Enclosure

def choose (u : Segment) (w : Crate) (f g : Enclosure) :=
  let x := u.extra*256*f.cost.cost w
  let y := u.extra*256*g.cost.cost w
  let s := Rays.extend ⟨0,1,1,0⟩ w f.start g.start x y
  let r := s.extend w f.stop g.stop x y
  (r.a+r.c,r.b+r.d)

def pair (u : Segment) (w : Crate) (f g : Enclosure) :=
  let k := f.choose u w g
  decide (0 ≤ k.1 ∧ 0 ≤ k.2) && (f.combine g k.1 k.2).check u w

theorem split_ok {u : Segment} {t : Param4} {f g : ℝ → ℝ} {z v : Enclosure}
    {w : Crate} {x : ℝ} (hf : z.tracks u t f) (hg : v.tracks u t g)
    (hw : w.has t) (hx : u.contains x) (hc : z.pair u w v) : 0 < f x ∨ 0 < g x := by
  simp only [pair,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact joint hf hg hw hx hc.1.1 hc.1.2 hc.2

end Enclosure
end Hepta.Offset

