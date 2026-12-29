module
public import Hepta.Play

@[expose] public section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate


inductive Tree where
  | out (j : ℕ)
  | close (v : Vote)
  | rule (l : Link) (sub rest : Tree)

/-- The incoming bit certifies inclusion in the polygon when true.
A false incoming bit leaves inclusion undetermined. -/
def Tree.check (s : Spec) (w : Strip) : Tree → Track → Bool → ℕ → Bool
  | .out j,p,forced,_ => forced && w.observe s p j false
  | .close v,p,forced,m => (forced || w.within s p) && v.check s m
  | .rule l sub rest,p,forced,m =>
      sub.check s w (l.next s p) l.bit (l.init s) &&
      rest.check s w p forced (ban m (l.src s) l.bit)

theorem allow_zero (v : Key → Bool) : Allow v 0 := by intro k; simp

theorem Tree.sound {s : Spec} {L : Layout 7} {ρ : ℂ} {t : ℝ} {x : ℂ}
    (a : Play s L ρ t x) {w : Strip} (hw : w.Holds s t)
    (g : Iso) (p : Track) (hp : p.lawful) (he : g x = p.val s ρ t)
    (b : Bool) (hb : b → a.w.mother g) (m : ℕ) (hm : Allow (a.state g) m)
    (tr : Tree) (ht : tr.check s w p b m) : False := by
  induction tr generalizing g p b m with
  | out j =>
    rw [check,Bool.and_eq_true] at ht
    exact Strip.outside a.f.h hw hp ht.2 (he ▸ a.w.weak g (hb ht.1))
  | close v =>
    rw [check,Bool.and_eq_true,Bool.or_eq_true] at ht
    apply Vote.refute (a.labels g _) hm v ht.2
    rcases ht.1 with h|h
    · exact hb h
    · exact a.w.in_of g (by rw [he]; exact Strip.inner a.f.h hw hp h)
  | rule l sub rest ih ir =>
    rw [check,Bool.and_eq_true] at ht
    apply ir g p hp he b hb _ _ ht.2
    apply hm.more
    intro hc
    apply ih (a.child g l) _ (l.lawful s p hp) (a.travel g p he l) l.bit _ _ _ ht.1
    · exact fun h => a.forced g l (hc.trans h)
    · unfold Link.init
      apply (allow_zero _).more
      rw [a.keep,hc]
      simp

structure Slice where
  r : ℤ
  j : ℕ
  a : ℕ
  tree : Tree

def itinerary (s : Spec) : List Slice → ℤ → Bool
  | [],l => decide (1048576 ≤ l)
  | q::r,l => decide (q.a ≤ 16) && q.tree.check s ⟨l,q.r⟩ (.start q.j q.a) true 0 &&
      itinerary s r q.r

structure Ticket where
  i : Fin 5
  n : ℕ
  cases : List Slice

def Ticket.accept (s : Spec) (q : Ticket) :=
  decide (0 < s.unit) && s.side q.i q.n && itinerary s q.cases (-1048576)

theorem Ticket.refute {s : Spec} {L : Layout 7} {ρ : ℂ} {t : ℝ} (q : Ticket)
    (hq : q.accept s) (f : Fits s L ρ t) : False := by
  rw [accept,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hq
  have hd : 0 < (s.unit:ℝ) := by exact_mod_cast hq.1.1
  have he := abs_le.mp (f.limit hq.1.2)
  -- The right endpoint is included, even on the final slice.
  have aux (cases : List Slice) (l : ℤ) (hl : (l:ℝ) ≤ t*s.unit) (hn : cases ≠ [])
      (hok : itinerary s cases l) : False := by
    induction cases generalizing l with
    | nil => contradiction
    | cons c rest ih =>
      rw [itinerary,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hok
      by_cases hr : t*s.unit ≤ (c.r:ℝ)
      · let x := (Track.start c.j c.a).val s ρ t
        obtain ⟨w⟩ := Germ.exists_germ L (Track.begin_mem f.h c.j c.a hok.1.1 s t)
        let a : Play s L ρ t x := ⟨f,w⟩
        exact Tree.sound a (w:=⟨l,c.r⟩) ⟨hd,hl,hr⟩ (IsometryEquiv.refl ℂ)
          (.start c.j c.a) (by exact decide_eq_true hok.1.1) rfl true
          (fun _ => w.root) 0 (allow_zero _) _ hok.1.2
      · apply ih c.r (le_of_not_ge hr) _ hok.2
        intro hz
        have h := hok.2
        rw [hz,itinerary,decide_eq_true_eq] at h
        exact hr (he.2.trans (by exact_mod_cast h))
  apply aux q.cases (-1048576) (by norm_num; exact he.1) _ hq.2
  intro hz
  have h := hq.2
  rw [hz,itinerary,decide_eq_true_eq] at h
  norm_num at h

end Hepta.Q42

