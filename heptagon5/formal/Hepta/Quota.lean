module
public import Hepta.TrioLaw

@[expose] public section
noncomputable section
namespace Hepta.Diagram
open Complex Jet
open scoped ComplexConjugate


/-- The central pair, two ordinary pairs with their conjugates, and
a pair adjacent to an extra singular mode with its conjugate. -/
structure Bands where
  c : ℕ
  l : ℕ
  r : ℕ
  t : ℕ

def twice (m : ℕ) (E : List ℕ) := E ++ E.map (opp m)
def Bands.modes (b : Bands) (m : ℕ) :=
  pairAt b.c ++ twice m (pairAt b.l) ++ twice m (pairAt b.r) ++ twice m (trioAt b.t)

variable {m : ℕ} {g : Fin 5 → Placement} (D : Diagram g m)

structure Split (b : Bands) : Prop where
  center : D.PairWindow b.c
  left : D.PairWindow b.l
  right : D.PairWindow b.r
  wing : D.TrioWindow b.t
  limit : ∀ n, D.Observe (b.modes m) n → 8 ≤ n

/-- The eleven alternatives are independent of the particular angle data. -/
inductive Event (c l r : Residual) (t : Coupled) : Prop where
  | wideL : l.vanishes → Event c l r t
  | wideR : r.vanishes → Event c l r t
  | free : t.free → Event c l r t
  | acrossC : t.across → c.vanishes → Event c l r t
  | acrossD : t.across → l.det=0 → r.det=0 → Event c l r t
  | backC : t.back → c.vanishes → Event c l r t
  | backD : t.back → l.det=0 → r.det=0 → Event c l r t
  | dual : t.dual → Event c l r t
  | ca : c.vanishes → l.det=0 → r.det=0 → t.a=0 → Event c l r t
  | cb : c.vanishes → l.det=0 → r.det=0 → t.b=0 → Event c l r t
  | cd : c.vanishes → l.det=0 → r.det=0 → t.d=0 → Event c l r t

variable [NeZero m] {D} {b : Bands}

theorem Split.count (h : D.Split b) {c l r t : ℕ} (hc : D.Observe (pairAt b.c) c)
    (hl : D.Observe (pairAt b.l) l) (hr : D.Observe (pairAt b.r) r) (ht : D.Observe (trioAt b.t) t) :
    8 ≤ c + (l+l) + (r+r) + (t+t) :=
  h.limit _ (((hc.append hl.double).append hr.double).append ht.double)

theorem Split.consequence (h : D.Split b) :
    Event (D.relay b.c) (D.relay b.l) (D.relay b.r) (D.joint b.t) := by
  by_contra hn
  have hl := h.left.one fun e => hn (.wideL e)
  have hr := h.right.one fun e => hn (.wideR e)
  have ht := h.wing.two fun e => hn (.free e)
  have aux : (D.relay b.c).vanishes ∨
      ((D.relay b.l).det=0 ∧ (D.relay b.r).det=0) := by
    apply or_iff_not_imp_left.mpr
    intro he
    have hc := h.center.one he
    constructor
    · by_contra hh
      have := h.count hc (h.left.none hh) hr ht
      omega
    by_contra hh
    have := h.count hc hl (h.right.none hh) ht
    omega
  have ht' : D.Observe (trioAt b.t) 1 := by
    apply h.wing.one
    · intro e
      exact hn (aux.elim (.acrossC e) fun f => .acrossD e f.1 f.2)
    · intro e
      exact hn (aux.elim (.backC e) fun f => .backD e f.1 f.2)
    exact fun e => hn (.dual e)
  have hc : (D.relay b.c).vanishes := by
    by_contra hh
    have := h.count (h.center.one hh) hl hr ht'
    omega
  have hc' : D.Observe (pairAt b.c) 2 := Observe.full _ _
  have dl : (D.relay b.l).det=0 := by
    by_contra hh
    have := h.count hc' (h.left.none hh) hr ht'
    omega
  have dr : (D.relay b.r).det=0 := by
    by_contra hh
    have := h.count hc' hl (h.right.none hh) ht'
    omega
  have := h.count hc' hl hr (h.wing.none (fun e => hn (.ca hc dl dr e))
    (fun e => hn (.cb hc dl dr e)) (fun e => hn (.cd hc dl dr e)))
  omega

end Hepta.Diagram

