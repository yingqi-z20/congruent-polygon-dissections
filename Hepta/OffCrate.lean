module
public import Hepta.OffWeight

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ}

structure Crate where
  c : Slab
  x : Slab
  y : Slab
  e : Slab

def Crate.has (w : Crate) (t : Param4) := w.c.has t.c ∧ w.x.has t.x ∧ w.y.has t.y ∧ w.e.has t.e
def wide : Crate := ⟨.base 8,.base 4,.base 4,.base 16⟩

theorem Crate.wide {t : Param4} (h : t.legal) : Offset.wide.has t := by
  exact ⟨Slab.initial (by norm_num; linarith only [h.1.1]),Slab.initial (by norm_num; exact h.1.2.1),
    Slab.initial (by norm_num; exact h.1.2.2),Slab.initial (by norm_num; exact h.2)⟩

inductive Dim where | c | x | y | e
def Crate.cut (w : Crate) (d : Dim) (b : Bool) : Crate :=
  let f := if b then Slab.right else Slab.left
  match d with
  | .c => {w with c := f w.c}
  | .x => {w with x := f w.x}
  | .y => {w with y := f w.y}
  | .e => {w with e := f w.e}

theorem Crate.cover {t : Param4} {w : Crate} (h : w.has t) (d : Dim) :
    (w.cut d false).has t ∨ (w.cut d true).has t := by
  have ha := Slab.cover h.1
  have hb := Slab.cover h.2.1
  have hc := Slab.cover h.2.2.1
  have hd := Slab.cover h.2.2.2
  cases d <;> simp only [cut,has,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> tauto

end Hepta.Offset

