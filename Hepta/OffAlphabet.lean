module
public import Hepta.PetalLogic

@[expose] public section
namespace Hepta.Offset


/-- At a rotated location the first two bits describe the point and its
    reflection in G(X). The next two describe the middle tile, then X, SX
    and the polygon. -/
structure Digit where
  q : Bool
  r : Bool
  s : Bool
  t : Bool
  a : Bool
  b : Bool
  p : Bool
  deriving DecidableEq, Repr

namespace Digit
def valid (d : Digit) (z : Bool) : Prop :=
  d.q.toNat ≤ z.toNat ∧ d.r.toNat ≤ z.toNat ∧
  z.toNat + d.s.toNat + d.a.toNat + d.b.toNat = d.p.toNat+d.q.toNat ∧
  z.toNat + d.t.toNat + d.a.toNat + d.b.toNat = d.p.toNat+d.r.toNat

instance (d : Digit) (z : Bool) : Decidable (d.valid z) := by unfold valid;infer_instance

def options : Bool → List Digit
  | false =>
    [⟨false,false,false,false,false,false,false⟩,
     ⟨false,false,false,false,true,false,true⟩,
     ⟨false,false,false,false,false,true,true⟩,
     ⟨false,false,true,true,false,false,true⟩]
  | true =>
    [⟨false,false,false,false,false,false,true⟩,
     ⟨true,true,false,false,false,false,false⟩,
     ⟨true,true,false,false,true,false,true⟩,
     ⟨true,true,false,false,false,true,true⟩,
     ⟨true,true,true,true,false,false,true⟩,
     ⟨true,false,true,false,false,false,true⟩,
     ⟨false,true,false,true,false,false,true⟩]

set_option maxHeartbeats 800000 in
theorem covers (d : Digit) (z : Bool) (h : d.valid z) : d ∈ options z := by
  have ha : ∀ (a b c e f g k u : Bool), (Digit.mk a b c e f g k).valid u →
      (Digit.mk a b c e f g k)∈options u := by decide +kernel
  exact ha _ _ _ _ _ _ _ _ h

def port (x y a b : Bool) : ℕ :=
  if x=y then x.toNat+2*a.toNat else 4+x.toNat+(if b=a then 2 else 0)

def id (d : Digit) := port d.q d.r d.s d.t
def permit (d : Digit) (rev : Bool) :=
  if rev then port d.t d.s d.r d.q else port d.s d.t d.q d.r

end Digit

structure Row where
  v : Digit
  w : Digit
  u : Digit
  deriving DecidableEq, Repr

namespace Row
def atK (h : Row) (k : ℕ) := if k=0 then h.v else if k=1 then h.w else h.u
def total (h : Row) (b : Bool) := h.v.q.toNat+h.w.q.toNat+h.u.q.toNat = b.toNat ∧
  h.v.r.toNat+h.w.r.toNat+h.u.r.toNat = b.toNat

def allowed (h : Row) (b : Bool) := h.total b ∧ ∀ k < 3, (h.atK k).valid b

def table : List Row :=
  [false,true].flatMap fun d =>
    (Digit.options d).flatMap fun v =>
      (Digit.options d).flatMap fun w =>
        (Digit.options d).filterMap fun u =>
          if (v.q.toNat+w.q.toNat+u.q.toNat=d.toNat ∧
              v.r.toNat+w.r.toNat+u.r.toNat=d.toNat) then some ⟨v,w,u⟩ else none

theorem entry {h : Row} {b : Bool} (ha : h.allowed b) : h ∈ table := by
  apply List.mem_flatMap.mpr
  refine ⟨b,by cases b <;> simp,List.mem_flatMap.mpr ⟨h.v,
    Digit.covers _ _ (ha.2 0 (by decide)),List.mem_flatMap.mpr
      ⟨h.w,Digit.covers _ _ (ha.2 1 (by decide)),List.mem_filterMap.mpr
        ⟨h.u,Digit.covers _ _ (ha.2 2 (by decide)),?_⟩⟩⟩⟩
  exact ite_eq_left ha.1

theorem size : table.length = 82 := by decide +kernel
theorem six : table.all (fun r => [0,1,2].all (fun i =>
    [false,true].all (fun b => decide ((r.atK i).permit b < 6)))) := by decide +kernel

end Row
end Hepta.Offset
