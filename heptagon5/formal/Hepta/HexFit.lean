module
public import Hepta.HexModel

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hex
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hex) {j k : ℕ}


theorem original (F : Frame) (i : Fin 3) (z : ℂ) :
    F.L.f i.succ.succ z = swapConj (F.P i).rev (F.t i+(F.u i:ℂ)*z) := by
  rw [← F.fit,pack_more]
  cases h : (F.P i).rev <;> simp [Frame.t,Frame.u,Placement.atPt,Placement.alignedU,
    Placement.alignedT,h,← inv_eq_conj (Circle.norm_coe _)]

theorem match_first (z : ℂ) : M.a+(M.u:ℂ)*M.toW z=z := by
  rw [a,u,Circle.coe_inv,toW_apply,mul_add,neg_mul,neg_add_cancel_left,inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]

theorem fit (i) (z : ℂ) : (M.g i).atPt z=M.L.f i z := by
  obtain ⟨y,rfl⟩ := M.toW.surjective z
  rw [L,Layout.reindex_apply,Circle.coe_one,one_mul]
  change _=M.F.L.f (M.order i) (M.toW.symm (M.toW y))
  rw [IsometryEquiv.symm_apply_apply]
  fin_cases i
  · change M.a+(M.u:ℂ)*M.toW y=M.F.L.f 0 y
    rw [M.match_first,← M.F.fit]
    simp [one,Placement.atPt]
  · change conj M.a+((M.u⁻¹:Circle):ℂ)*conj (M.toW y)=M.F.L.f 1 y
    rw [Circle.coe_inv,inv_eq_conj (Circle.norm_coe _),← map_mul,← map_add,M.match_first,
      ← M.F.fit]
    simp [flip,Placement.atPt]
  · change M.A+(M.r:ℂ)*M.toW y=M.F.L.f M.T.x.succ.succ y
    rw [original,M.T.first,swapConj_false,A,toW_apply,M.T.left,Circle.coe_mul,r]
    ring
  · change M.B+((M.r⁻¹:Circle):ℂ)*M.toW y=M.F.L.f M.T.y.succ.succ y
    rw [original,M.T.second,swapConj_false,B,toW_apply,M.T.right,Circle.coe_mul,r,
      Circle.coe_inv,inv_eq_conj (Circle.norm_coe _)]
    ring
  · change swapConj M.rev M.C+((1:Circle):ℂ)*swapConj M.rev (M.toW y)=M.F.L.f M.T.z.succ.succ y
    rw [original,← show M.rev = (M.F.P M.T.z).rev from rfl,Circle.coe_one,one_mul,C,toW_apply]
    cases M.rev <;> simp <;> ring

theorem realizes : M.L.realizes M.g := by
  intro i
  simp only [Placement.image_eq,Layout.part,show (M.g i).atPt=M.L.f i from funext (M.fit i)]

theorem pow (i : Fin 5) : (M.g i).u^M.m=1 := by
  have hu := (M.period.mp (dvd_refl _)).2
  have hr : M.r^M.m=1 := Circle.ext (by
    rw [Circle.coe_pow,Circle.coe_one]
    exact (M.prim.pow_eq_one_iff_dvd _).mpr M.six_dvd)
  fin_cases i <;> simp [g,hu,hr]

def D : Diagram M.g M.m where
  origin _ := 1
  normalized i := by simpa [normCoeffs] using M.pow i

theorem axis : M.D.axis=1 := by simp [D,Diagram.axis]

end Hepta.Mirror.Hex

