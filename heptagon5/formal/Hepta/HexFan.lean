module
public import Hepta.HexAligned
public import Hepta.ArcAll

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hex
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hex) {j k : ℕ}


def bouquet : Iso := M.toW.trans (IsometryEquiv.addLeft M.A)

def tripleIndex : Equiv.Perm (Fin 5) := (Equiv.swap 2 3).trans M.perm

theorem bouquet_apply (x : ℂ) : M.bouquet x=M.A+M.p+(M.F.u M.T.z:ℂ)*x := by
  change M.A+M.toW x=_
  rw [M.toW_apply,add_assoc]

theorem bouquet_slope (x : ℂ) : M.bouquet x=M.bouquet 0+(M.F.u M.T.z:ℂ)*x := by
  rw [M.bouquet_apply,M.bouquet_apply,mul_zero,add_zero]

theorem rev_pow : (M.r:ℂ)^5 = conj (M.r:ℂ) := by
  rw [← inv_eq_conj (Circle.norm_coe _)]
  apply mul_left_cancel₀ (Circle.coe_ne_zero M.r)
  rw [mul_inv_cancel₀ (Circle.coe_ne_zero M.r),← pow_succ',M.prim.pow_eq_one]

theorem outer_one (x : ℂ) :
    M.F.L.f (M.tripleIndex 2) x = (M.A.re:ℂ)+(M.r:ℂ)^5*(M.bouquet x - M.A.re) := by
  change M.F.L.f M.T.y.succ.succ x=_
  rw [original,M.T.second,swapConj_false,Complex.conj_eq_iff_re.mp M.realA,
    M.rev_pow,M.bouquet_apply,M.equal,B,M.T.right,Circle.coe_mul,Circle.coe_inv,r,
    inv_eq_conj (Circle.norm_coe _)]
  ring

theorem outer_two (x : ℂ) :
    M.F.L.f (M.tripleIndex 3) x = (M.A.re:ℂ)+(M.r:ℂ)*(M.bouquet x - M.A.re) := by
  change M.F.L.f M.T.x.succ.succ x=_
  rw [original,M.T.first,swapConj_false,Complex.conj_eq_iff_re.mp M.realA,
    M.bouquet_apply,A,M.T.left,Circle.coe_mul,r]
  ring

theorem main_copy (x : ℂ) : M.F.L.f (M.tripleIndex 4) x =
    swapConj M.rev (M.bouquet x+(M.C-M.A)) := by
  change M.F.L.f M.T.z.succ.succ x=_
  rw [original,M.bouquet_apply,rev,C]
  congr 1
  ring

def fan (he : M.C=M.A) : Petal.Fan M.F.L 6 where
  pos := by decide
  η := M.r
  unit := Circle.norm_coe _
  cyc := M.prim.pow_eq_one
  c := M.A.re
  g := M.bouquet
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
  before := M.outer_one
  after := M.outer_two
  middle x := by rw [M.main_copy,he,sub_self,add_zero]

theorem offset (hc : Arc.Proof6) : M.C≠M.A := by
  intro he
  exact Arc.block6 hc (M.fan he) M.prim (Circle.norm_coe _) M.bouquet_slope

end Hepta.Mirror.Hex
