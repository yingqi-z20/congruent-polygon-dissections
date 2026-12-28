module
public import Hepta.OffClause

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ} {L : Layout 7}

namespace Dual

structure Gate where
  z : Atom
  legal : z.r.valid

variable {s : ℕ}
def Clause.select (c : Clause s) (i : ℕ) : Gate :=
  match h : c.zs[i]? with
  | none => ⟨⟨.seed 0 0,0,false⟩,show good 0 by decide⟩
  | some z => ⟨z,c.legal z (List.mem_of_getElem? h)⟩

def Gate.lo (z : Gate) : Sign := ⟨z.z,false⟩
def Gate.hi (z : Gate) : Sign := ⟨z.z,true⟩

/-- A goal that can be discharged either directly by reflection, or by
combining two smaller goals already checked in other modules. -/
def Closed (s : ℕ) (u : Segment) (g : List Sign) : Prop :=
  ∀ {L : Layout 7} {F : Model L} {ρ : ℂ} {t : Param4} {x : ℝ},
    Actual s F ρ t x → u.contains x → Lies ρ t x g → False

inductive Tree (s : ℕ) where
  | endRay (w : Ray)
  | endClause (c : Clause s) (ws : List Shot)
  | bisect (l r : Tree s)
  | fork (z : Gate) (a b : Tree s)

def Tree.check : Tree s → Segment → List Sign → Bool
  | .endRay w,u,g => (sum (g.map (Sign.bound u)) w).pass
  | .endClause c ws,u,g => hits u g c.zs ws
  | .bisect l r,u,g => l.check u.left g && r.check u.right g
  | .fork z a b,u,g => a.check u (z.lo::g) && b.check u (z.hi::g)

variable {u : Segment} {g : List Sign}

theorem Closed.bisect (ha : Closed s u.left g) (hb : Closed s u.right g) :
    Closed s u g := by
  intro L F ρ t x f hx hg
  rcases Segment.cover hx with h|h
  · exact ha f h hg
  · exact hb f h hg

theorem Closed.fork (z : Gate) (ha : Closed s u (z.lo::g)) (hb : Closed s u (z.hi::g)) :
    Closed s u g := by
  intro L F ρ t x f hx hg
  rcases le_or_gt (z.z.val ρ t x) 0 with h|h
  · exact ha f hx (hg.cons ⟨z.legal,h⟩)
  · exact hb f hx (hg.cons ⟨z.legal,h⟩)

theorem Tree.sound (b : Tree s) (h : b.check u g) : Closed s u g := by
  induction b generalizing u g with
  | endRay w =>
    intro L F ρ t x f hx hg
    exact impossible f hx hg h
  | endClause c ws =>
    intro L F ρ t x f hx hg
    exact finish f hx hg c h
  | bisect _ _ ia ib =>
    rw [check,Bool.and_eq_true] at h
    exact Closed.bisect (ia h.1) (ib h.2)
  | fork z _ _ ia ib =>
    rw [check,Bool.and_eq_true] at h
    exact Closed.fork z (ia h.1) (ib h.2)

end Dual
end Hepta.Offset

