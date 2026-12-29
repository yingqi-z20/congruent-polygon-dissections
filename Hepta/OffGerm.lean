module
public import Hepta.OffModel

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Petal
open scoped Classical

namespace Model
variable {L : Layout 7} (F : Model L) {x : ℂ}


theorem first_eq (u : Iso) (b : Bool) :
    (F.site u 0 b).trans (L.f (F.perm 0)).symm = F.site u 0 b := by
  ext y : 1
  rw [IsometryEquiv.trans_apply,eq_comm,IsometryEquiv.eq_symm_apply,F.single]

theorem second_eq (u : Iso) (b : Bool) :
    (F.site u 0 b).trans (L.f (F.perm 1)).symm = F.site u 0 (!b) := by
  ext y : 1
  rw [IsometryEquiv.trans_apply,eq_comm,IsometryEquiv.eq_symm_apply,F.paired,site_apply,site_apply]
  cases b <;> simp

theorem before_eq (u : Iso) (b : Bool) :
    (F.site u 0 b).trans (L.f (F.perm 2)).symm =
      (F.site u (if b then 2 else 1) b).trans F.g.symm := by
  ext y : 1
  rw [IsometryEquiv.trans_apply,IsometryEquiv.trans_apply,eq_comm,IsometryEquiv.eq_symm_apply,
      F.before,IsometryEquiv.apply_symm_apply,site_apply,site_apply]
  have hg : F.ω^2*F.ω=1 := F.cyc
  cases b
  · simp only [swapConj_false,pow_zero,one_mul,add_sub_cancel,Bool.false_eq_true,ite_false,
      pow_one,add_sub_cancel_left,← mul_assoc,hg]
  · simp only [swapConj_true,pow_zero,one_mul,add_sub_cancel,ite_true,map_add,conj_ofReal,map_mul,
      add_sub_cancel_left,← F.revω,conj_conj,← mul_assoc]
    rw [F.revω,hg,one_mul,map_sub,conj_ofReal,add_sub_cancel]

theorem after_eq (u : Iso) (b : Bool) :
    (F.site u 0 b).trans (L.f (F.perm 3)).symm =
      (F.site u (if b then 1 else 2) b).trans F.g.symm := by
  ext y : 1
  rw [IsometryEquiv.trans_apply,IsometryEquiv.trans_apply,eq_comm,IsometryEquiv.eq_symm_apply,
      F.after,IsometryEquiv.apply_symm_apply,site_apply,site_apply]
  have hg : F.ω*F.ω^2=1 := by rw [mul_comm];exact F.cyc
  cases b
  · simp only [swapConj_false,pow_zero,one_mul,add_sub_cancel,Bool.false_eq_true,ite_false,
      add_sub_cancel_left,← mul_assoc,hg]
  · simp only [swapConj_true,pow_zero,one_mul,add_sub_cancel,ite_true,pow_one,map_add,conj_ofReal,
      map_mul,add_sub_cancel_left,F.revω,← mul_assoc,hg,map_sub]

theorem third_eq (u : Iso) (b : Bool) :
    (F.site u 0 b).trans (L.f (F.perm 4)).symm =
      (F.site (u.trans F.back) 0 (b ^^ F.rev)).trans F.g.symm := by
  ext y : 1
  rw [IsometryEquiv.trans_apply,IsometryEquiv.trans_apply,eq_comm,IsometryEquiv.eq_symm_apply,
      F.middle,IsometryEquiv.apply_symm_apply,site_apply,site_apply,IsometryEquiv.trans_apply,F.back_apply]
  cases b <;> cases F.rev <;> simp <;> ring

variable (w : Germ L x)

def q (u : Iso) (k : ℕ) (b : Bool) := present w ((F.site u k b).trans F.g.symm)
def singleAt (u : Iso) (b : Bool) := present w (F.site u 0 b)

theorem law (u : Iso) (b : Bool) :
    (F.q w u 1 b).toNat + (F.q w u 2 b).toNat +
    (F.q w (u.trans F.back) 0 (b ^^ F.rev)).toNat +
    (F.singleAt w u false).toNat + (F.singleAt w u true).toNat = (inside w u).toNat := by
  have hp : inside w (F.site u 0 b) = inside w u := by
    have hh : inside w (F.site u 0 b) = inside w (F.site u 0 false) := by
      simp only [inside,site,w.symm _ _ (mirror_map _)]
    rwa [F.site_zero] at hh
  have eq := total w (F.site u 0 b)
  rw [← Equiv.sum_comp F.perm,hp] at eq
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at eq
  change (present w ((F.site u 0 b).trans (L.f (F.perm 0)).symm)).toNat +
    ((present w ((F.site u 0 b).trans (L.f (F.perm 1)).symm)).toNat +
    ((present w ((F.site u 0 b).trans (L.f (F.perm 2)).symm)).toNat +
    ((present w ((F.site u 0 b).trans (L.f (F.perm 3)).symm)).toNat +
     (present w ((F.site u 0 b).trans (L.f (F.perm 4)).symm)).toNat))) = _ at eq
  rw [F.first_eq,F.second_eq,F.before_eq,F.after_eq,F.third_eq] at eq
  cases b <;> simp only [q,singleAt,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,
    ite_true] at eq ⊢ <;> omega

end Model
end Hepta.Offset
