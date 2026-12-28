module
public import Hepta.OffModel

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hex
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hex) {j k : ℕ}


open Petal

def aim := M.bouquet.trans (around M.A.re (u:=-1) (by simp))

theorem aim_eq (x : ℂ) : M.aim x=(M.A.re:ℂ)-(M.bouquet x-M.A.re) := by
  rw [aim,IsometryEquiv.trans_apply,around_apply]
  ring

theorem aim_slope (x : ℂ) : M.aim x=M.aim 0+(-(M.F.u M.T.z:ℂ))*x := by
  rw [M.aim_eq,M.aim_eq,M.bouquet_slope x]
  ring

def model (ne : M.C≠M.A) : Offset.Model M.F.L where
  c := M.A.re
  e := (M.C-M.A).re
  en := by
    intro he
    have hr := Complex.conj_eq_iff_re.mp (show conj (M.C-M.A)=M.C-M.A by
      rw [map_sub,M.realC,M.realA])
    rw [he,ofReal_zero] at hr
    exact ne (sub_eq_zero.mp hr.symm)
  ω := -(M.r:ℂ)
  unit := by rw [norm_neg,Circle.norm_coe]
  rel := by
    have hr : (M.r:ℂ)^2-M.r+1=0 := M.T.eqn
    linear_combination hr
  g := M.aim
  rev := M.rev
  perm := M.tripleIndex
  single x := by
    change M.F.L.f 0 x=x
    rw [← M.F.fit]
    simp [one,Placement.atPt]
  paired x := by
    change M.F.L.f 1 x=conj x
    rw [← M.F.fit]
    simp [flip,Placement.atPt]
  before x := by
    rw [M.outer_one,M.aim_eq,M.rev_pow,M.rs']
    have hr : (M.r:ℂ)^2-M.r+1=0 := M.T.eqn
    linear_combination (M.bouquet x-M.A.re)*hr
  after x := by
    rw [M.outer_two,M.aim_eq]
    ring
  middle x := by
    rw [M.main_copy,M.aim_eq,Complex.conj_eq_iff_re.mp (show conj (M.C-M.A)=M.C-M.A by
      rw [map_sub,M.realC,M.realA])]
    congr 1
    ring

end Hepta.Mirror.Hex
