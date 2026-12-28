module
public import Hepta.TestTree

@[expose] public section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate


def row42 (i : ℕ) : Run := runs.getD i ⟨.id,.id,.id,.id⟩

def NoLine (w : Run) (l : Line) : Prop :=
  ∀ {L : Layout 7} {z : ℂ}, Pose L z w → ¬ l.realizes L z

theorem exclude_line {w : Run} {l : Line}
    (cert : ∀ u ∈ reps, ∃ q : Ticket, q.accept ⟨w,u,l⟩) : NoLine w l := by
  rintro L z h ⟨t,ht⟩
  obtain ⟨u,hu,ρ,f,rfl⟩ := locate h.prim
  obtain ⟨q,hq⟩ := cert u hu
  exact q.refute hq (show Fits _ L ρ t from ⟨f,h,ht⟩)

def Vote.nil (e : Step) : Vote := .caseOf e (fun _ => .void)
def Vote.one (e : Step) (i : Fin 5) (v : Vote) : Vote :=
  .caseOf e (fun j => if j=i then v else .void)
def Vote.two (e : Step) (i k : Fin 5) (v w : Vote) : Vote :=
  .caseOf e (fun j => if j=i then v else if j=k then w else .void)

end Hepta.Q42

