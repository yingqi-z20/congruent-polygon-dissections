module
public import Hepta.NoLarge84

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

theorem as_triad (hh : F.h=3) (hd : F.straight) :
    ∃ M : Triad.Model, M.Fits F.L ∧ M.a=F.u 0 := by
  have ha : F.D.agrees 1 := by
    have he := F.basic
    rwa [r,d,ite_eq_left hd.uniform,hh,show 3/3=1 from rfl] at he
  have hu := F.eq_parts.mp ha
  rw [(F.straight_sum hd 1).1,(F.straight_sum hd 1).2,pow_one,pow_one,pow_one] at hu
  let w := F.u 1 / F.u 0
  have hw : IsPrimitiveRoot (w:ℂ) 3 := by
    apply (IsPrimitiveRoot.iff (by decide : 0<3)).mpr
    refine ⟨?_,fun k hk hl he => ?_⟩
    · have ht : w^3=1 := by rw [show w=F.u 1/F.u 0 from rfl,div_pow,div_eq_one,← F.flat.mp (dvd_of_eq hh) 1]
      rw [← Circle.coe_pow,ht,Circle.coe_one]
    · have he' : F.u 0 ^ k = F.u 1 ^ k := by
        have hv : w^k=1 := Circle.ext (by rw [Circle.coe_pow,he,Circle.coe_one])
        rw [show w=F.u 1/F.u 0 from rfl,div_pow,div_eq_one] at hv
        exact hv.symm
      exact Nat.not_dvd_of_pos_of_lt hk hl (triangle_three hu he')
  have ht : IsOfFinOrder (F.u 0:ℂ) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨F.m,F.mpos,by rw [← Circle.coe_pow,F.u_pow,Circle.coe_one]⟩
  let M : Triad.Model := ⟨F.u 0,w,hw,ht.pow,0,(F.P 0).t,(F.P 1).t,(F.P 2).t⟩
  have e₁ : F.u 0 * w = F.u 1 := by simp [w]
  have e₂ : F.u 0 * w^2 = F.u 2 := by
    have hh := M.cube
    change (w:ℂ)^2+(w:ℂ)+1=0 at hh
    apply Circle.ext
    rw [Circle.coe_mul,Circle.coe_pow]
    rw [← e₁,Circle.coe_mul] at hu
    linear_combination (F.u 0:ℂ)*hh - hu
  have ht' (i) : F.u i = (F.P i).u := by simp [u,Placement.alignedU,hd _]
  refine ⟨M,fun i z => ?_,rfl⟩
  rw [← F.fit]
  fin_cases i
  · rfl
  · rfl
  · change (F.P 0).t+(F.u 0:ℂ)*z=(pack F.P (0:Fin 3).succ.succ).atPt z
    rw [pack_more,Placement.atPt,ht',ite_eq_right (by simp [hd _])]
  · change (F.P 1).t+((F.u 0*w:Circle):ℂ)*z=(pack F.P (1:Fin 3).succ.succ).atPt z
    rw [pack_more,Placement.atPt,e₁,ht',ite_eq_right (by simp [hd _])]
  · change (F.P 2).t+((F.u 0*w^2:Circle):ℂ)*z=(pack F.P (2:Fin 3).succ.succ).atPt z
    rw [pack_more,Placement.atPt,e₂,ht',ite_eq_right (by simp [hd _])]

theorem triad (hh : F.h=3) : ∃ (L : Layout 7) (M : Triad.Model), M.Fits L := by
  have hu : F.unified := (F.thirds F.basic).mp (by rw [hh];exact dvd_mul_left ..)
  obtain ⟨G,hd,_,he⟩ := F.direct_form hu
  obtain ⟨M,h,_⟩ := G.as_triad (he.trans hh) hd
  exact ⟨G.L,M,h⟩

end Hepta.Mirror.Frame

