module
public import Hepta.FineDual
public import Hepta.MixBoard

@[expose] public section
noncomputable section
namespace Hepta.Mirror
open Complex Jet
open scoped ComplexConjugate


namespace Frame
variable (F : Frame)

def reverse : Frame where
  L := Fine.reverseLayout F.L
  P i := ⟨(F.P i).rev,(F.P i).u⁻¹,conj (F.P i).t⟩
  fit := by
    intro i z
    rw [Fine.reverse_apply,← F.fit]
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp [one,Placement.atPt]
    · rw [show (0:Fin 4).succ = 1 from rfl];simp [flip,Placement.atPt]
    rw [pack_more,pack_more]
    cases h : (F.P k).rev <;> simp [Placement.atPt,h,Circle.coe_inv,inv_eq_conj (Circle.norm_coe _)]

theorem reverse_u (i) : F.reverse.u i = (F.u i)⁻¹ := by
  cases h : (F.P i).rev <;> simp [u,Placement.alignedU,reverse,h]

theorem reverse_t (i) : F.reverse.t i = conj (F.t i) := by
  cases h : (F.P i).rev <;> simp [t,Placement.alignedT,reverse,h]

theorem reverse_h : F.reverse.h=F.h := by
  have he (k) : F.reverse.h ∣ k ↔ F.h ∣ k := by
    simp [F.reverse.flat,F.flat,F.reverse_u]
  exact Nat.dvd_antisymm ((he _).mpr dvd_rfl) ((he _).mp dvd_rfl)

theorem reverse_m : F.reverse.m=F.m := by
  have he (k) : F.reverse.m ∣ k ↔ F.m ∣ k := by
    simp [F.reverse.period_iff,F.period_iff,F.reverse_u]
  exact Nat.dvd_antisymm ((he _).mpr dvd_rfl) ((he _).mp dvd_rfl)

end Frame

namespace Hub
variable (M : Hub)

def dual : Hub where
  F := M.F.reverse
  high := by rw [M.F.reverse_h];exact M.high
  x := M.x
  y := M.y
  z := M.z
  first := M.first
  second := M.second
  cover := M.cover
  c := M.c
  A := conj M.A
  common i := by rw [M.F.reverse_t,M.common,map_add,map_mul,conj_ofReal,
    M.F.reverse_u,Circle.coe_inv,inv_eq_conj (Circle.norm_coe _)]
  direct h := by rw [conj_conj];exact Ne.symm (M.direct h)
  mixed h := by rw [← conj_ofReal M.c,← map_add]; exact (map_ne_zero_iff _ (RingHom.injective _)).mpr (M.mixed h)

theorem dual_a : M.dual.a=M.a⁻¹ := by
  change M.F.reverse.u M.x / M.F.reverse.u M.z = _
  rw [M.F.reverse_u,M.F.reverse_u,inv_div_inv,Hub.a,inv_div]
theorem dual_b : M.dual.b=M.b⁻¹ := by
  change M.F.reverse.u M.y / M.F.reverse.u M.z = _
  rw [M.F.reverse_u,M.F.reverse_u,inv_div_inv,Hub.b,inv_div]
theorem dual_u : M.dual.u=M.u⁻¹ := by
  change (M.F.reverse.u M.z)⁻¹=_
  rw [M.F.reverse_u];rfl
theorem dual_t : M.dual.t=conj M.t := by simp [t,dual]

theorem dual_non (hr : M.rev=true) (hn : ¬M.AP) : ¬M.dual.AP := by
  rintro (h|⟨he,_⟩)
  · apply hn
    left
    rw [M.dual_a,M.dual_b,← mul_inv,inv_eq_one] at h
    exact h
  change M.rev=false at he
  rw [hr] at he
  contradiction

end Hub
end Hepta.Mirror

