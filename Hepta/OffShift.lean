module
public import Hepta.OffOrbit

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Petal

namespace Model
variable {L : Layout 7} (F : Model L) {x : ℂ}

open scoped Classical
variable (w : Germ L x)


def d (i : ℕ) := conj (F.ω^i)*(F.e:ℂ)

theorem d0 : F.d 0=F.e := by simp [d]
theorem d1 : F.d 1=F.ω^2*(F.e:ℂ) := by simp only [d,pow_one,F.revω]
theorem d2 : F.d 2=F.ω*(F.e:ℂ) := by simp only [d,← F.revω,conj_conj]

theorem dsum : F.d 0+F.d 1+F.d 2=0 := by
  rw [F.d0,F.d1,F.d2]
  linear_combination (F.e:ℂ)*F.rel

theorem d_re : (F.d 2).re=(F.d 1).re := by
  rw [F.d2,F.d1,← F.revω]
  simp

theorem d_ne : F.d 2 ≠ F.d 1 := by
  rw [F.d2,F.d1]
  intro he
  have ht := mul_right_cancel₀ (ofReal_ne_zero.mpr F.en) he
  exact F.not_one (mul_left_cancel₀ (norm_ne_zero_iff.mp (show ‖F.ω‖≠0 by rw [F.unit];exact one_ne_zero))
    (by rw [mul_one,← pow_two,ht.symm]))

theorem d_cross : (F.d 0).re ≠ (F.d 1).re := by
  have ht := congrArg Complex.re F.dsum
  simp only [add_re,F.d_re,F.d0,ofReal_re,zero_re] at ht
  rw [F.d0,ofReal_re]
  exact fun h => F.en (by linarith only [ht,h])

def place (u : Iso) (z : ℂ) := u.trans (IsometryEquiv.addLeft ((F.c:ℂ)+z-u x))

theorem place_apply (u : Iso) (z t : ℂ) :
    F.place (x:=x) u z t=F.c+z-u x+u t := rfl

theorem place_self (u : Iso) : F.place (x:=x) u (u x-F.c)=u := by
  ext t : 1
  rw [place_apply]; ring

theorem place_back (u : Iso) (z : ℂ) (i : ℕ) :
    (F.site (F.place (x:=x) u z) i false).trans F.back =
      F.site (F.place (x:=x) (u.trans F.back) (F.d i-z)) i false := by
  have h₁ : F.ω^i*F.d i=F.e := by
    rw [d,←mul_assoc,mul_conj',norm_pow,F.unit,one_pow]
    simp
  ext t : 1
  simp only [IsometryEquiv.trans_apply,site_apply,back_apply,place_apply,swapConj_false]
  linear_combination -h₁

def charge (u : Iso) (i : ℕ) (z : ℂ) := F.diff w (F.place (x:=x) u z) i

theorem charge_back (u : Iso) (i : ℕ) (z : ℂ) :
    F.charge w (u.trans F.back) i (F.d i-z) =
    (if F.rev then -1 else 1)*F.charge w u i z := by
  rw [charge,charge,F.diff_move,F.diff_move w (F.place u z),← F.place_back,F.diff_back]

theorem charge_sum (u : Iso) (z : ℂ) :
    F.charge w u 0 (z+F.d 0)+F.charge w u 1 (z+F.d 1)+F.charge w u 2 (z+F.d 2)=0 := by
  have h (i : ℕ) : F.charge w u i (z+F.d i)=
      (if F.rev then -1 else 1)*F.charge w (u.trans F.back) i (-z) := by
    simpa [back_back,sub_neg_eq_add,add_comm] using F.charge_back w (u.trans F.back) i (-z)
  rw [h,h,h,←mul_add,←mul_add]
  unfold charge
  rw [F.diff_sum,mul_zero]

theorem charge_pair (u : Iso) (i : ℕ) (z : ℂ) (h : F.charge w u i z≠0) :
    z∈Paired F.room (F.d i) := by
  have he : F.charge w (u.trans F.back) i (F.d i-z)≠0 := by
    rw [F.charge_back]
    exact mul_ne_zero (by split <;> norm_num) h
  unfold charge at h he
  constructor
  · simpa [place_apply] using F.diff_room w _ h
  · simpa [place_apply] using F.diff_room w _ he

theorem compact (u : Iso) (i : ℕ) : CompactCharge (F.charge w u i) := by
  refine ⟨1+‖(F.c:ℂ)‖,fun z h => ?_⟩
  have ht := Q42.frame_disk ((F.charge_pair w u i z h).1 0)
  rw [pow_zero,one_mul] at ht
  have hh := (norm_sub_le ((F.c:ℂ)+z) (F.c:ℂ)).trans (add_le_add_left ht _)
  rwa [add_sub_cancel_left] at hh

end Model
end Hepta.Offset
