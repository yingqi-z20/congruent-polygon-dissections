module
public import Hepta.OffProof
public import Hepta.OffLocal

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Petal

namespace Model
variable {L : Layout 7} (F : Model L) {x : ℂ}

open scoped Classical
variable (w : Germ L x)


def next (u : Iso) (e : Edge) : Iso :=
  match e.kind with
  | .q => (F.site u e.k e.mirror).trans F.g.symm
  | .x => (F.site u e.k e.mirror).trans F.g
  | .j => (F.site u e.k false).trans F.back

def walk : Path → Iso
  | [] => IsometryEquiv.refl ℂ
  | e::p => F.next (walk p) e

def states (p : Path) := F.row w (F.walk p)

def allowedAt (p : Path) (j : ℕ) := F.free (F.walk p x-F.c+F.d j)

theorem follow (u : Iso) {e : Edge} (he : e.k<3) :
    e.ask (F.row w u) = e.response (F.row w (F.next u e)) F.rev := by
  rw [Edge.ask,F.row_at w u he,Edge.response,next]
  cases e with
  | mk b k m =>
    cases b
    · cases m <;> simp [row,digit,singleAt,q]
    · have h (g : Iso) : (g.trans F.g).trans F.g.symm=g := by ext z : 1; simp
      cases m <;> simp [row,digit,singleAt,q,h,site_add]
    · cases hr : F.rev <;>
        simp [row,digit,Digit.id,Digit.permit,q,hr,F.site_add,F.back_back]

theorem world : World (F.states w) (F.allowedAt (x:=x)) := by
  refine ⟨fun _ => F.row_entry w _,?_,?_,fun p e he => ⟨F.rev,F.follow w _ he⟩⟩
  · change inside w (F.site (IsometryEquiv.refl ℂ) 0 false) = true
    simp only [inside,site_zero,decide_eq_true_eq,w.root]
  · intro p i hi hh
    exact F.supported w _ hi (F.row_same w _ hi hh)

theorem polygon {p : Path} {k t : ℕ} (h : w.mother (F.site (F.walk p) k false) ↔ t=0) :
    Agrees (F.states w) (F.allowedAt (x:=x)) ⟨p,.polygon k t⟩ := by
  intro hk
  change ((F.row w (F.walk p)).atK k).p=_
  rw [F.row_at w _ hk]
  simp only [digit,inside,h]

end Model
end Hepta.Offset
