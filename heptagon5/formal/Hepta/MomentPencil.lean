module
public import Hepta.BeamShift

@[expose] public section
noncomputable section
namespace Hepta.Pencil
open Complex Jet
open scoped ComplexConjugate

open Module

abbrev State := Duo × Duo × Duo

theorem six : finrank ℂ State = 6 := by simp [State,Duo,finrank_prod]

def sliceDiff : Duo →ₗ[ℂ] ℂ where
  toFun v := v false - v true
  map_add' v u := by simp;ring
  map_smul' a v := by simp;ring

theorem sliceDiff_apply (v) : sliceDiff v = v false - v true := rfl

end Hepta.Pencil

namespace Hepta.Mirror.Frame
open Pencil Jet
open scoped ComplexConjugate
variable (F : Frame)

def bend (s : ℕ) (w z : ℂ) (v : State) :=
  F.beam (s-1) 1 0 w z v.2.1 + F.beam (s+1) 0 1 w z v.2.2 + F.beam s 1 1 w z v.1

/-- The six rows, in order: one angular row, the difference of the
second-order rows, and two first-order rows on either side. -/
def pencil (s : ℕ) (w z : ℂ) : State →ₗ[ℂ] State where
  toFun v :=
    (duo (F.beam s 0 0 w z v.1 false) (sliceDiff (F.bend s w z v)),
      F.beam (s-1) 0 0 w z v.2.1 + F.beam s 0 1 w z v.1,
      F.beam (s+1) 0 0 w z v.2.2 + F.beam s 1 0 w z v.1)
  map_add' x y := by
    ext b <;> cases b <;> simp [bend] <;> abel
  map_smul' a x := by
    ext b <;> cases b <;> simp [bend,smul_add,mul_add]

theorem linear (s : ℕ) (z w : ℂ) (v) :
    F.pencil s 1 z v = F.pencil s 1 w v + (z-w) • F.pencil s 0 1 v := by
  ext b <;> cases b <;> simp only [pencil,LinearMap.coe_mk,AddHom.coe_mk,Prod.fst_add,
    Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    duo_false,duo_true,sliceDiff_apply,bend,beam_apply] <;> ring

structure Law (s : ℕ) (z : ℂ) (v : State) : Prop where
  angular : F.beam s 0 0 1 z v.1 false = 0
  second : sliceDiff (F.bend s 1 z v) = 0
  before : F.beam (s-1) 0 0 1 z v.2.1 + F.beam s 0 1 1 z v.1 = 0
  after : F.beam (s+1) 0 0 1 z v.2.2 + F.beam s 1 0 1 z v.1 = 0

theorem law_iff (s z v) : F.pencil s 1 z v = 0 ↔ F.Law s z v := by
  constructor
  · intro h
    exact ⟨congrArg (fun x : State => x.1 false) h,congrArg (fun x : State => x.1 true) h,
      congrArg (fun x : State => x.2.1) h,congrArg (fun x : State => x.2.2) h⟩
  intro h
  refine Prod.ext (funext fun b => ?_) (Prod.ext h.before h.after)
  cases b
  exact h.angular
  exact h.second

end Hepta.Mirror.Frame

