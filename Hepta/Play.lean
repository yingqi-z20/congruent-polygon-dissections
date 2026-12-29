module
public import Hepta.Ballot

@[expose] public section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate


/-- A move between two copies of the same Boolean event. -/
structure Link where
  e : Step
  i : Fin 5
  rev : Bool
  bit : Bool

def Link.src (l : Link) (s : Spec) :=
  if l.rev then Key.atSlot s l.e l.i else Key.center l.e
def Link.dst (l : Link) (s : Spec) :=
  if l.rev then Key.center Step.id else Key.atSlot s Step.id l.i

def Link.next (l : Link) (s : Spec) (p : Track) :=
  if l.rev then (p.roll l.e).retreat s l.i else (p.roll l.e).advance s l.i

def Link.init (l : Link) (s : Spec) := ban 0 (l.dst s) (!l.bit)

theorem Link.lawful (l : Link) (s : Spec) (p : Track) (hp : p.lawful) : (l.next s p).lawful := by
  unfold next
  split <;> exact hp

noncomputable section

structure Play (s : Spec) (L : Layout 7) (ρ : ℂ) (t : ℝ) (x : ℂ) where
  f : Fits s L ρ t
  w : Germ L x

namespace Play
variable {s : Spec} {L : Layout 7} {ρ : ℂ} {t : ℝ} {x : ℂ}
    (a : Play s L ρ t x)

def event (g : Iso) (k : Key) : Prop :=
  let h := g.trans (k.r.motion a.f.h)
  match k.label with
  | none => a.w.piece h
  | some i => a.w.piece (h.trans (L.f i).symm)

open scoped Classical
def state (g : Iso) (k : Key) : Bool := decide (a.event g k)

theorem center (g : Iso) (e : Step) :
    a.state g (Key.center e) ↔ a.w.piece (g.trans (e.motion a.f.h)) := by rw [state,decide_eq_true_eq]; rfl

theorem atSlot (g : Iso) (e : Step) (i : Fin 5) :
    a.state g (Key.atSlot s e i) ↔ a.w.piece ((g.trans (e.motion a.f.h)).trans (L.f i).symm) := by
  unfold Key.atSlot
  split
  · rename_i h
    have hi := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp h).1
    rw [a.center]
    apply iff_of_eq (congrArg a.w.piece ?_)
    apply IsometryEquiv.ext
    intro y
    simp only [IsometryEquiv.trans_apply,Step.motion_apply,Step.chain_act a.f.h]
    rw [a.f.anchor hi]
    generalize e.act ρ (g y) = z
    obtain ⟨q,rfl⟩ := ((s.rot i).motion a.f.h).surjective z
    rw [IsometryEquiv.symm_apply_apply,Step.motion_apply,Step.back_act a.f.h]
  · rw [state,decide_eq_true_eq]; rfl

theorem labels (g : Iso) (hg : a.w.mother g) : Ballots s (a.state g) := by
  intro e he
  let u := g.trans (e.motion a.f.h)
  have hu := (a.w.symm g _ (Step.preserves a.f.h e he)).mpr hg
  obtain ⟨i,hi⟩ := (a.w.coverage u).mp hu
  refine ⟨i,fun j => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [a.atSlot,decide_eq_true_eq]
  exact ⟨fun h => a.w.unique u h hi,fun h => by subst j; exact hi⟩

def child (g : Iso) (l : Link) :=
  (g.trans (l.e.motion a.f.h)).trans (if l.rev then (L.f l.i).symm else L.f l.i)

theorem travel (g : Iso) (p : Track) (hg : g x = p.val s ρ t) (l : Link) :
    a.child g l x = (l.next s p).val s ρ t := by
  simp only [child,IsometryEquiv.trans_apply,Step.motion_apply,hg,Link.next]
  split
  · rw [Track.undo a.f,Track.roll_val]
  · rw [Track.go a.f,Track.roll_val]

theorem keep (g : Iso) (l : Link) :
    a.state (a.child g l) (l.dst s) = a.state g (l.src s) := by
  have hid (f : Iso) : f.trans (Step.id.motion a.f.h) = f := by
    ext y : 1
    rw [IsometryEquiv.trans_apply,Step.motion_apply,Step.id_act]
  apply Bool.eq_iff_iff.mpr
  unfold Link.src Link.dst child
  split
  · rw [a.center,a.atSlot,hid]
  · rw [a.atSlot,a.center,hid]
    apply iff_of_eq (congrArg a.w.piece ?_)
    ext y : 1
    simp

theorem forced (g : Iso) (l : Link) (h : a.state g (l.src s)) :
    a.w.mother (a.child g l) := by
  unfold Link.src at h
  unfold child
  split at h
  · rename_i hr
    simp only [hr,↓reduceIte]
    rw [a.atSlot] at h
    have ht := a.w.image _ h 0
    rw [show L.f 0 = IsometryEquiv.refl ℂ from IsometryEquiv.ext a.f.fixed] at ht
    exact ht
  · rename_i hr
    simp only [hr]
    rw [a.center] at h
    exact a.w.image _ h l.i

end Play
end
end Hepta.Q42

