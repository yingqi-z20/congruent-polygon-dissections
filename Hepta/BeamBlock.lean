module
public import Hepta.PencilDimension

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Pencil

def t (i) := (F.P i).alignedT

def slice (j p q : ℕ) (b : Bool) : ℂ :=
  ∑ i, if (F.P i).rev=b then (F.u i:ℂ)^j * F.t i^p * conj (F.t i)^q else 0

theorem slice_zero (j b) : F.slice j 0 0 b = F.component j b := by
  simp [slice,component]

def gate (p q : ℕ) := (0:ℂ)^p * 0^q

/-- Homogeneous coordinates w,z put the varying phase in one linear pencil.
The identity, reflection and three additional placements are kept separate. -/
def beam (j p q : ℕ) (w z : ℂ) : Duo →ₗ[ℂ] Duo where
  toFun v b := (z*gate p q + w*F.slice j p q b)*v false +
    (w*gate p q + z*conj (F.slice j p q (!b)))*v true
  map_add' x y := by funext b; simp only [Pi.add_apply];ring
  map_smul' c x := by funext b; simp;ring

theorem beam_apply (j p q w z v b) : F.beam j p q w z v b =
    (z*gate p q + w*F.slice j p q b)*v false +
      (w*gate p q + z*conj (F.slice j p q (!b)))*v true := rfl

theorem beam_add (j p q w z v) :
    F.beam j p q 1 z v = F.beam j p q 1 w v + (z-w) • F.beam j p q 0 1 v := by
  funext b
  simp only [beam_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem plain (j p q : ℕ) : F.D.panel j p q = ⟨gate p q+F.slice j p q false,
    gate p q+conj (F.slice j p q true)⟩ := by
  have hu (i) : xy (F.D.coeff i) = ((F.g i).u:ℂ) := F.values i
  have ht (i) : F.D.trans false i = (F.g i).t := by
    simp [Diagram.trans,Diagram.row,Placement.vec,vect]
  have e (a : Placement) (b : Bool) :
      (if a.rev=b then (a.u:ℂ)^j * a.t^p * conj a.t^q else 0) =
      swapConj b (if a.rev=b then (a.alignedU:ℂ)^j * a.alignedT^p * conj a.alignedT^q else 0) := by
    cases b <;> cases h : a.rev <;>
      simp [Placement.alignedU,Placement.alignedT,h,← inv_eq_conj (Circle.norm_coe _)]
  let f (b : Bool) (a : Placement) :=
    if a.rev=b then (a.u:ℂ)^j*a.t^p*conj a.t^q else 0
  have he (b) : F.D.panelSum j p q b = gate p q + swapConj b (F.slice j p q b) := by
    simp only [Diagram.panelSum,hu,ht]
    change (∑ i, f b (pack F.P i)) = _
    rw [pack_sum]
    cases b <;>
      simp only [f,e,slice,u,t,swapConj_true,swapConj_false,map_sum,one,flip,gate,
        Placement.alignedU,Placement.alignedT] <;> simp
  rw [Diagram.panel,he,he];rfl

end Hepta.Mirror.Frame

