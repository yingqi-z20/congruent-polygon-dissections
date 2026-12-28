module
public import Hepta.PetalSigns

@[expose] public section
noncomputable section
namespace Hepta.Petal
open Complex
open scoped ComplexConjugate


inductive Book (α : Type) where
  | leaf (v : α)
  | fork (l r : Book α)

namespace Book
variable {α β : Type}

def get : Book α → ℕ → α
  | .leaf x,_ => x
  | .fork l r,i => if i%2=0 then l.get (i/2) else r.get (i/2)

def map (f : α → β) : Book α → Book β
  | .leaf x => .leaf (f x)
  | .fork l r => .fork (l.map f) (r.map f)

def all (f : α → Bool) : Book α → Bool
  | .leaf x => f x
  | .fork l r => l.all f && r.all f

theorem get_map (f : α → β) (b : Book α) (i : ℕ) : (b.map f).get i = f (b.get i) := by
  induction b generalizing i with
  | leaf => rfl
  | fork l r hl hr =>
    simp only [map,get]
    split <;> simp only [hl,hr]

theorem get_all {f : α → Bool} {b : Book α} (h : b.all f) (i : ℕ) : f (b.get i) := by
  induction b generalizing i with
  | leaf => exact h
  | fork l r hl hr =>
    rw [all,Bool.and_eq_true] at h
    rw [get]
    split
    · exact hl h.1 _
    · exact hr h.2 _

end Book

inductive Plan where
  | proof (i : ℕ)
  | split (d : Coord) (l r : Plan)

def Plan.check (b : Book (List Plane)) : Plan → Box → Bool
  | .proof i,w => (b.get i).all (fun v => v.accept w)
  | .split d l r,w => l.check b (w.cut d false) && r.check b (w.cut d true)

theorem Plan.both {b : Book (List Plane)} {d : Coord} {p q : Plan} {w : Box}
    (hl : p.check b (w.cut d false)) (hr : q.check b (w.cut d true)) :
    (Plan.split d p q).check b w := (Bool.and_eq_true _ _).mpr ⟨hl,hr⟩

theorem Plan.pick {b : Book (List Plane)} {w : Box} {t : Param} (hw : w.has t)
    {p : Plan} (h : p.check b w) : ∃ i, ∀ v ∈ b.get i, (v.e:ℝ) < v.val t := by
  induction p generalizing w with
  | proof i =>
    rw [check] at h
    exact ⟨i,fun v hv => Plane.strict hw (List.all_eq_true.mp h v hv)⟩
  | split d l r hl hr =>
    rw [check,Bool.and_eq_true] at h
    rcases Box.cover hw d with ha|ha
    · exact hl ha h.1
    · exact hr ha h.2

def Block (s : Setup) := ∀ {L : Layout 7} {F : Fan L s.n} {ρ : ℂ} {t : Param},
  ¬Instance s F ρ t

theorem block {s : Setup} (b : Book Witness) (p : Plan) (ht : Complete s.n (table s.n))
    (h : b.all (Witness.check s)) (hp : p.check (b.map (Witness.region s)) initial) :
    Block s := by
  intro L F ρ t f
  obtain ⟨i,hi⟩ := Plan.pick (Box.initial f.box) hp
  rw [Book.get_map] at hi
  exact Witness.exclude f ht (Book.get_all h i) hi

end Hepta.Petal
