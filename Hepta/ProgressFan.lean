module
public import Hepta.FreeTouch
public import Hepta.FineBase

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal

def acting (hap : M.a*M.b=1) : Fan M.F.L M.h where
  pos := M.F.hpos
  η := M.a
  unit := Circle.norm_coe M.a
  cyc := by rw [← Circle.coe_pow,M.roots.1,Circle.coe_one]
  c := M.c
  g := M.toW.trans (IsometryEquiv.addLeft (M.c:ℂ))
  rev := M.rev
  perm := (Equiv.swap 2 3).trans M.perm
  single z := by
    change M.F.L.f (M.order 0) z=z
    rw [← M.original,M.single,M.match_first]
  paired z := by
    change M.F.L.f (M.order 1) z=conj z
    rw [← M.original,M.paired,M.single,M.match_first]
  before z := by
    change M.F.L.f (M.order 3) z=M.c+(M.a:ℂ)^(M.h-1)*(M.c+M.toW z-M.c)
    have he : M.a^(M.h-1)=M.b := by
      apply mul_left_cancel (a:=M.a)
      rw [← pow_succ',show M.h-1+1=M.h by have := M.nine;omega,M.roots.1,hap]
    rw [← M.original,M.right,add_sub_cancel_left,← Circle.coe_pow,he]
  after z := by
    change M.F.L.f (M.order 2) z=M.c+(M.a:ℂ)*(M.c+M.toW z-M.c)
    rw [← M.original,M.left,add_sub_cancel_left]
  middle z := by
    change M.F.L.f (M.order 4) z=swapConj M.rev (M.c+M.toW z)
    rw [← M.original,M.third]

theorem ap_block (ha : M.AP) (hc : Fine.Checked M.h) : False := by
  obtain ⟨G,hh,_,he⟩ := M.middle ha
  rw [← hh] at hc
  have hd : G.h∣1260 := by
    rcases G.small_progression he with h|h|h|h <;> rw [h] <;> decide
  have hp : IsPrimitiveRoot (G.a:ℂ) G.h :=
    (G.generator he).map_of_injective (f:=Circle.coeHom) Circle.coe_injective
  apply Fine.check_fan (G.acting he) hd hc (G.ap_center he) hp (Circle.norm_coe (G.F.u G.z))
  intro z
  change G.c+G.toW z=G.c+G.toW 0+(G.F.u G.z:ℂ)*z
  rw [G.toW_apply,G.toW_apply,mul_zero,add_zero,add_assoc]

end Hepta.Mirror.Hub
