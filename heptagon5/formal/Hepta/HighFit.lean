module
public import Hepta.HighPack

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}


theorem original (i : Fin 5) (z : ℂ) : M.L.f i (M.toW z)=M.F.L.f (M.order i) z := by
  rw [L,Layout.reindex_apply,Circle.coe_one,one_mul]
  change M.F.L.f (M.order i) (M.toW.symm (M.toW z)) = _
  rw [IsometryEquiv.symm_apply_apply]

theorem match_first (z : ℂ) : M.t+(M.u:ℂ)*M.toW z=z := by
  rw [t,u,Circle.coe_inv,toW_apply,p,mul_add,inv_mul_cancel_left₀ (Circle.coe_ne_zero _),
    inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]
  ring

theorem single (z : ℂ) : M.L.f 0 z=M.t+(M.u:ℂ)*z := by
  obtain ⟨w,rfl⟩ := M.toW.surjective z
  rw [M.original,M.match_first,← M.F.fit]
  change (one:Placement).atPt w=w
  simp [one,Placement.atPt]

theorem paired (z : ℂ) : M.L.f 1 z=conj (M.L.f 0 z) := by
  obtain ⟨w,rfl⟩ := M.toW.surjective z
  rw [M.original,M.original,← M.F.fit,← M.F.fit]
  change (flip:Placement).atPt w=conj ((one:Placement).atPt w)
  simp [one,flip,Placement.atPt]

theorem align (i : Fin 3) (z : ℂ) :
    M.F.L.f i.succ.succ z =
      swapConj (M.F.P i).rev (M.c+((M.F.u i/M.F.u M.z:Circle):ℂ)*M.toW z) := by
  rw [Hex.original,M.common i,M.toW_apply,p,Circle.coe_div,
    mul_add (_ / _),← mul_assoc (_ / _) _ M.A,← mul_assoc (_ / _) _ z,
    div_mul_cancel₀ _ (Circle.coe_ne_zero _),add_assoc]

theorem left (z : ℂ) : M.L.f 2 z=M.c+(M.a:ℂ)*z := by
  obtain ⟨w,rfl⟩ := M.toW.surjective z
  rw [M.original]
  change M.F.L.f M.x.succ.succ w=_
  rw [M.align,M.first,swapConj_false];rfl

theorem right (z : ℂ) : M.L.f 3 z=M.c+(M.b:ℂ)*z := by
  obtain ⟨w,rfl⟩ := M.toW.surjective z
  rw [M.original]
  change M.F.L.f M.y.succ.succ w=_
  rw [M.align,M.second,swapConj_false];rfl

theorem third (z : ℂ) : M.L.f 4 z=swapConj M.rev (M.c+z) := by
  obtain ⟨w,rfl⟩ := M.toW.surjective z
  rw [M.original]
  change M.F.L.f M.z.succ.succ w=_
  rw [M.align,div_self',Circle.coe_one,one_mul];rfl

theorem uniform : M.F.unified ↔ M.rev=false := by
  constructor
  · exact fun he => (he M.z).trans ((he M.x).symm.trans M.first)
  intro h
  have e (i) : (M.F.P i).rev=false := by
    rcases M.cover i with rfl|rfl|rfl
    · exact M.first
    · exact M.second
    · exact h
  exact fun i => (e i).trans (e _).symm

theorem direct_shift (hr : M.rev=false) : M.t ≠ conj M.t := by
  simpa [t] using M.direct (M.uniform.mpr hr)

theorem mixed_shift (hr : M.rev=true) : M.t ≠ M.c := by
  intro he
  apply M.mixed (by rw [M.uniform,hr];decide)
  rw [← he,t,add_neg_cancel]

end Hepta.Mirror.Hub

