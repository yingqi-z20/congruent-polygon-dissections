module
public import Hepta.BowBounds
public import Hepta.BowIndex
public import Hepta.BowBranch
public import Hepta.BowTangent
public import Hepta.BowPins

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub.Bar
open Complex Jet
open scoped ComplexConjugate

open Gr
variable {M : Hub} (B : M.Bar) {j k : ℕ}

open scoped Classical
open Bow

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}


variable {w : Box}

theorem aim (hw : w.Has B.angles) (a : Aim) (h : (a.mask B.job).testBit B.idx=true) :
    (a.plane B.job w).holds B.pt := by
  cases a with
  | bound j => exact B.bounds hw j
  | base e k j => exact Shot.sound hw (B.before e k j)
  | intoX e i j => exact Shot.sound hw (B.outside e (B.use_bit (i:=i) h) j)
  | intoY e i k j => exact Shot.sound hw (B.inside e (B.use_bit (i:=i) h) k j)
  | tangent e i b =>
    rw [Aim.mask] at h
    split at h
    next hh =>
      simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,beq_iff_eq] at hh
      exact Shot.sound hw (B.slant hh.1 e (B.use_bit h) hh.2 b)
    simp at h
  | pin l b n j =>
    rw [Aim.mask] at h
    split at h
    next hh =>
      simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,decide_eq_true_eq] at hh
      exact Shot.sound hw (B.pins_ok hh.1.1 hh.1.2
        (fun he => hh.2.resolve_left (by simp [he])) b j)
    simp at h

theorem sum_ok (hw : w.Has B.angles) (s : ListSum) (h : (Bow.mask B.job s).testBit B.idx=true) :
    (Bow.sum B.job w s).holds B.pt := by
  induction s with
  | nil => exact Plane.zero_holds
  | cons x t ih =>
    obtain ⟨a,n⟩ := x
    rw [Bow.mask,Nat.testBit_and,Bool.and_eq_true] at h
    exact ((B.aim hw a h.1).times n).add (ih h.2)

theorem drop_ok (hw : w.Has B.angles) (s : ListSum)
    (h : (Bow.drop B.job w s).testBit B.idx=true) : False := by
  unfold Bow.drop at h
  split at h
  next hh => exact Plane.conflict (B.sum_ok hw s h) hh
  simp at h

theorem union_ok (hw : w.Has B.angles) (l : List ListSum)
    (h : (Bow.union B.job w l).testBit B.idx=true) : False := by
  induction l with
  | nil => exact B.limit_bit hw h
  | cons x t ih =>
    rw [Bow.union,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (B.drop_ok hw x) ih

theorem sound (p : Plan) (hw : w.Has B.angles) (h : p.check B.job w) : False := by
  induction p generalizing w with
  | leaf l =>
    have hm := B.trim hw
    simp only [Plan.check,hm.live,Bool.false_or,beq_iff_eq] at h
    exact B.union_ok hm l (by rw [h];exact B.all_bit)
  | fork j l r ihl ihr =>
    simp only [Plan.check,Bool.and_eq_true] at h
    rcases (B.trim hw).split j with hh|hh
    · exact ihl hh h.1
    exact ihr hh h.2

theorem blocked (h : Bow.Closed B.job) : False := by
  obtain ⟨p,hp⟩ := h
  exact B.sound p B.start hp

end Hepta.Mirror.Hub.Bar

