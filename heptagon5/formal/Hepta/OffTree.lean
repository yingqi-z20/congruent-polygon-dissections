module
public import Hepta.OffPort

@[expose] public section
namespace Hepta.Offset


open Bits

inductive Note where
  | polygon (k side : ℕ)
  | center (k j : ℕ) (minus : Bool) (r side : ℕ)
  deriving Repr

inductive Proof where
  | stop
  | see (note : Note) (rest : Proof)
  | visit (e : Edge) (child rest : Proof)
  deriving Repr

abbrev Path := List Edge

structure Query where
  path : Path
  note : Note
  deriving Repr

def compatible (denied : ℕ) (r : Row) :=
  [0,1,2].all fun i =>
    (r.atK i).q == (r.atK i).r ||
    [0,1,2].any fun j => !(i==j) && !denied.testBit j

def require (k : ℕ) (yes : Bool) := mark (fun r => (r.atK k).p==yes)

structure Effect where
  cases : ℕ
  denied : ℕ

namespace Effect
def empty : Effect := ⟨Bits.all,0⟩
def finish (a : Effect) := if a.denied=0 then a.cases else a.cases &&& mark (compatible a.denied)
def see (a : Effect) : Note → Effect
  | .polygon k i =>
    if k<3 then {a with cases := a.cases &&& require k (decide (i=0))} else a
  | .center k .. =>
    if k<3 then {a with denied := a.denied ||| 2^k} else a
def visit (a : Effect) (e : Edge) (h : Effect) :=
  if e.k<3 then {a with cases := a.cases &&& e.message h.finish} else a
end Effect

namespace Proof
def facts : Proof → Path → List Query
  | .stop,_ => []
  | .see v s,p => ⟨p,v⟩ :: s.facts p
  | .visit e u s,p => u.facts (e::p) ++ s.facts p

def infer : Proof → Effect
  | .stop => .empty
  | .see v s => s.infer.see v
  | .visit e u s => s.infer.visit e u.infer

end Proof

structure Script where
  i : ℕ
  a : ℕ
  path : Path
  proof : Proof
  deriving Repr

def Script.queries (s : Script) := s.proof.facts s.path

def Script.check (s : Script) :=
  let a := s.proof.infer.finish
  if s.path.isEmpty then (a &&& require 0 true) == 0 else a==0

structure World (s : Path → Row) (free : Path → ℕ → Prop) : Prop where
  member : ∀ p, s p∈Row.table
  seed : (s []).v.p=true
  support : ∀ p i, i<3 → ((s p).atK i).q≠((s p).atK i).r → ∃ k < 3, k ≠ i ∧ free p k
  linked : ∀ p (e : Edge), e.k<3 → ∃ b, e.ask (s p) = e.response (s (e::p)) b

def Agrees (s : Path → Row) (free : Path → ℕ → Prop) (v : Query) :=
  match v.note with
  | .polygon k i => k<3 → ((s v.path).atK k).p = decide (i=0)
  | .center k .. => ¬free v.path k

def Holds (s : Path → Row) (free : Path → ℕ → Prop) (p : Path) (v : Effect) :=
  Sees (s p) v.cases ∧ ∀ i, v.denied.testBit i → ¬free p i

end Hepta.Offset
