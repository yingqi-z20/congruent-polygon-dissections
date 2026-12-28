module
public import Hepta.OffAlphabet

@[expose] public section
namespace Hepta.Offset


namespace Bits

def pick (p : Row → Bool) : List Row → ℕ
  | [] => 0
  | r::l => 2*pick p l+(p r).toNat

def mark (p : Row → Bool) := pick p Row.table
def all := mark (fun _ => true)

theorem get (p : Row → Bool) {r : Row} {l : List Row} {i : ℕ} (h : l[i]?=some r) :
    (pick p l).testBit i=p r := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero =>
      simp at h
      subst a
      rw [pick,Nat.testBit_zero]
      cases p r <;> simp [Nat.add_mod]
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      rw [pick,Nat.testBit_succ]
      have he : (2*pick p l+(p a).toNat)/2=pick p l := by cases p a <;> simp; omega
      rw [he,ih h]

def Sees (r : Row) (m : ℕ) := r∈Row.table ∧ ∀ i, Row.table[i]?=some r → m.testBit i

variable {r : Row} {a b : ℕ} {p : Row → Bool}

theorem Sees.ne (h : Sees r a) : a≠0 := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp h.1
  have := h.2 _ hi
  exact fun he => by simp [he] at this

theorem Sees.and (h : Sees r a) (h' : Sees r b) : Sees r (a &&& b) := by
  refine ⟨h.1,fun i hi => ?_⟩
  rw [Nat.testBit_and,h.2 i hi,h'.2 i hi];rfl

theorem Sees.or_left (h : Sees r a) : Sees r (a ||| b) := by
  refine ⟨h.1,fun i hi => ?_⟩
  rw [Nat.testBit_or,h.2 i hi];rfl

theorem Sees.or_right (h : Sees r b) : Sees r (a ||| b) := by
  rw [Nat.or_comm]
  exact h.or_left

theorem Sees.marked (hr : r∈Row.table) (hp : p r) : Sees r (mark p) :=
  ⟨hr,fun _ hi => (get _ hi).trans hp⟩

theorem Sees.every (hr : r∈Row.table) : Sees r all := marked hr rfl

theorem Sees.left (h : Sees r a) (hb : Bool) (k : Bool → ℕ) (ht : Sees r (k hb)) :
    decide ((a &&& k hb) ≠ 0) := decide_eq_true (h.and ht).ne

end Bits

inductive Kind
  | q
  | x
  | j
  deriving Repr

structure Edge where
  kind : Kind
  k : ℕ
  mirror : Bool
  deriving Repr

namespace Edge

def ask (e : Edge) (r : Row) :=
  let d := r.atK e.k
  match e.kind with
  | .q => (if e.mirror then d.r else d.q).toNat
  | .x => (if e.mirror then d.b else d.a).toNat
  | .j => d.id

def response (e : Edge) (r : Row) (b : Bool) :=
  match e.kind with
  | .q => r.v.a.toNat
  | .x => r.v.q.toNat
  | .j => r.v.permit b

end Edge
end Hepta.Offset
