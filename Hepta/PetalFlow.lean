module
public import Hepta.PetalTable
public import Hepta.PetalMask

@[expose] public section
namespace Hepta.Petal


/-- An edge of the tree. Forward moves start in a singleton copy, reverse
moves start with a copy from the three-element group. -/
structure Edge where
  fwd : Bool
  mirror : Bool
  k : ℕ

def State.word (s : State) (n : ℕ) (e : Edge) :=
  if e.fwd then (if e.mirror then s.b e.k else s.a e.k) else s.q (idx n e.mirror e.k)
def State.back (s : State) (e : Edge) := if e.fwd then s.q 0 else s.a 0

namespace Info

def set (z : Info) (n : ℕ) (e : Edge) (b : Bool) :=
  if e.fwd then
    if e.mirror then { z with b := z.b.mark e.k b } else { z with a := z.a.mark e.k b }
  else { z with q := z.q.mark (idx n e.mirror e.k) b }

def start (e : Edge) (b : Bool) :=
  if e.fwd then { empty with q := Mask.empty.mark 0 b }
  else { empty with a := Mask.empty.mark 0 b }

def look (z : Info) (k : ℕ) (b : Bool) := { z with p := z.p.mark k b }

variable {z : Info} {n k : ℕ} {e : Edge} {s : State} {b : Bool}
theorem Holds.set (h : z.Holds n s) (hk : e.k < n) (he : s.word n e = b) :
    (z.set n e b).Holds n s := by
  unfold Info.set
  unfold State.word at he
  split
  · rename_i ht
    rw [ite_eq_left ht] at he
    split
    · rename_i h'
      rw [ite_eq_left h'] at he
      exact ⟨h.1,h.2.1,h.2.2.1.mark hk he,h.2.2.2⟩
    · rename_i h'
      rw [ite_eq_right h'] at he
      exact ⟨h.1,h.2.1.mark hk he,h.2.2⟩
  · rename_i ht
    rw [ite_eq_right ht] at he
    exact ⟨h.1.mark (by unfold idx; split <;> omega) he,h.2⟩

theorem back (hn : 0<n) (he : s.back e = b) : (start e b).Holds n s := by
  have h := initial s n
  unfold start
  unfold State.back at he
  split
  · rename_i ht
    rw [ite_eq_left ht] at he
    exact ⟨h.1.mark (by omega) he,h.2⟩
  · rename_i ht
    rw [ite_eq_right ht] at he
    exact ⟨h.1,h.2.1.mark hn he,h.2.2⟩

theorem Holds.look (h : z.Holds n s) (hk : k<n) (he : s.p k=b) :
    (z.look k b).Holds n s := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.mark hk he⟩

end Info

inductive Path where
  | origin
  | next (p : Path) (e : Edge)

structure Observation where
  path : Path
  k : ℕ
  side : ℕ

/-- A zero side denotes strict inclusion. A positive side gives the
one-based index of a strictly violated supporting inequality. -/
def Observation.Valid (s : Path → State) (o : Observation) :=
  (s o.path).p o.k = decide (o.side=0)

structure World (n : ℕ) (s : Path → State) : Prop where
  pos : 0<n
  law : ∀ p, Law n (s p)
  root : (s .origin).p 0 = true
  share : ∀ p e, e.k<n → (s (p.next e)).back e = (s p).word n e

inductive Script where
  | stop
  | go (e : Edge) (t : Script)
  | see (k side : ℕ) (t : Script)
  | infer (e : Edge) (b : Bool) (sub t : Script)

namespace Script
def needs : Script → Path → List Observation
  | .stop,_ => []
  | .go e t,p => needs t (p.next e)
  | .see k j t,p => ⟨p,k,j⟩ :: needs t p
  | .infer e _ a t,p => needs a (p.next e) ++ needs t p

def check (n : ℕ) : Script → Info → Bool
  | .stop,z => z.impossible (table n)
  | .go e t,_ => decide (e.k<n) && check n t .empty
  | .see k j t,z => decide (k<n) && check n t (z.look k (decide (j=0)))
  | .infer e b sub t,z =>
      decide (e.k<n) && check n sub (Info.start e (!b)) && check n t (z.set n e b)

def accept (n : ℕ) (t : Script) := t.check n (Info.empty.look 0 true)

theorem reject {n : ℕ} (ht : Complete n (table n))
    {s : Path → State} (hs : World n s) (t : Script) (p : Path)
    (ho : ∀ o ∈ t.needs p, o.Valid s) {z : Info} (hz : z.Holds n (s p))
    (h : t.check n z) : False := by
  induction t generalizing p z with
  | stop => exact Info.sound ht (hs.law _) hz h
  | go e t ih =>
    rw [check,Bool.and_eq_true] at h
    exact ih _ ho (Info.initial _ _) h.2
  | see k j t ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [needs] at ho
    have he : (s p).p k = (decide (j=0)) := by
      exact ho _ (List.mem_cons_self ..)
    exact ih p (fun o h => ho o (List.mem_cons_of_mem _ h)) (hz.look h.1 he) h.2
  | infer e b sub t ih it =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [needs] at ho
    have hk := h.1.1
    have ha : (s p).word n e = b := by
      by_contra hc
      have hb : (s (p.next e)).back e = !b := by
        rw [hs.share p e hk]
        grind
      exact ih (p.next e) (fun o h => ho o (List.mem_append_left _ h)) (Info.back hs.pos hb) h.1.2
    exact it p (fun o h => ho o (List.mem_append_right _ h)) (hz.set hk ha) h.2

theorem sound {n : ℕ} (ht : Complete n (table n)) {s : Path → State} (hs : World n s)
    {t : Script} (h : t.accept n) (ho : ∀ o ∈ t.needs .origin, o.Valid s) : False :=
  reject ht hs _ _ ho ((Info.initial _ _).look hs.pos hs.root) h

end Script
end Hepta.Petal
