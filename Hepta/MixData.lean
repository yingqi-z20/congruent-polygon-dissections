module
public import Hepta.GapData

@[expose] public section
namespace Hepta.Mix.Play
open Gap


structure Request where
  F : ℕ
  B : ℕ
  deriving DecidableEq

structure Scene where
  fst : Request
  snd : Request
  extra : List Site
  rows : List Row

def start : List Row :=
  [⟨1,0,0,0,true⟩,⟨-1,1,0,0,true⟩,⟨-1,-1,0,1,true⟩]

def Scene.win (D : Scene) (n : Bool) := if n then D.snd else D.fst
def Scene.base (D : Scene) := start ++ D.rows

def forbidden (D : Scene) (p : Site) : Prop :=
  ¬ 6∣p.i-p.j ∨ (p.i= -p.j ∧ p.i.natAbs=3) ∨ (p.i=p.j ∧ p.i.natAbs=1) ∨ p ∈ D.extra

instance (D : Scene) (p : Site) : Decidable (forbidden D p) := by unfold forbidden;infer_instance

structure Piece where
  n : Bool
  u : Col

def tag (u : Col) (k : ℕ) : Bool := if k=2 then !u.b else u.b
def supply (p : Site) (b : Bool) (k : ℕ) : Col :=
  ⟨p.go (!b) k,if k=2 then !b else b⟩

def locate (C : List Piece) (n : Bool) (r : ℕ) : Bool × Site :=
  if r=0 then (n,origin) else
    match C[(r-1)/3]? with
    | none => (n,origin)
    | some w => (w.n,w.u.arm ((r-1)%3))

def collide (C : List Piece) (r s t : ℕ) : Bool :=
  match C[0]?,C[r]? with
  | some u,some v => u.n==v.n && tag u.u s==tag v.u t &&
      s<3 && t<3 && s != t && decide (u.u.arm s=v.u.arm t)
  | _,_ => false

def lower (w : Request) (p : Site) (k : ℤ) : Row := ⟨-224*p.i,-224*p.j,0,224*k-w.B,false⟩
def upper (w : Request) (p : Site) (k : ℤ) : Row := ⟨224*p.i,224*p.j,0,-224*k-w.F,false⟩

inductive Plan where
  | clash (r s t : ℕ)
  | deny (u : SumCode)
  | ban (p : Site) (k : ℤ) (m : ℕ) (u : SumCode) (n : ℕ) (v : SumCode)
  | pick (n : Bool) (r : ℕ) (b : Bool) (v w u : Plan)
  | cut (r : ℕ) (k : ℤ) (v w u : Plan)

def Plan.check (D : Scene) : Plan → List Piece → List Row → Bool
  | .clash r s t,C,_ => collide C r s t
  | .deny u,_,H => impossible (total H u)
  | .ban p k m u n v,_,H =>
      decide (forbidden D p) && bound (total H u) m (on p k) && bound (total H v) n (off p k)
  | .pick n r b v w u,C,H =>
    let q := locate C n r
    v.check D (⟨q.1,supply q.2 b 0⟩::C) H &&
    w.check D (⟨q.1,supply q.2 b 1⟩::C) H &&
    u.check D (⟨q.1,supply q.2 b 2⟩::C) H
  | .cut r k v w u,C,H =>
    let q := locate C false r
    let a := D.win q.1
    v.check D C (lower a q.2 k::H) && w.check D C (upper a q.2 k::H) &&
      (a.B==0 || a.F==0 || decide (forbidden D q.2) || u.check D C (on q.2 k::off q.2 k::H))

def Closed (D : Scene) := ∃ t : Plan, t.check D [] D.base

end Hepta.Mix.Play

