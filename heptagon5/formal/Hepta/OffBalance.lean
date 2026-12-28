module
public import Hepta.OffGerm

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


def number (u : Iso) (b : Bool) :=
  (F.q w u 0 b).toNat+(F.q w u 1 b).toNat+(F.q w u 2 b).toNat

def balanced (u : Iso) := F.number w u false = F.number w u true

theorem q_shift (u : Iso) (k j : ℕ) (b : Bool) :
    F.q w (F.site u k false) j b = F.q w u ((k+j)%3) b := by
  rw [q,q,site_add,site_mod]

theorem balance_turn (u : Iso) : F.balanced w (F.site u 1 false) ↔ F.balanced w u := by
  simp only [balanced,number,q_shift]
  norm_num
  omega

theorem balance_back (u : Iso) :
    F.balanced w (u.trans F.back) ↔ F.balanced w u := by
  have h₀ := F.law w u false
  have h₁ := F.law w u true
  have h₂ := F.law w (u.trans F.back) false
  have h₃ := F.law w (u.trans F.back) true
  rw [F.back_back] at h₂ h₃
  unfold balanced number
  cases h : F.rev <;> simp only [h,Bool.false_xor,Bool.true_xor,Bool.not_true,Bool.not_false] at h₀ h₁ h₂ h₃ <;> omega

def march (u : Iso) :=
  F.site (F.site ((F.site (u.trans F.back) 1 false).trans F.back) 1 false) 1 false

theorem balance_march (u : Iso) : F.balanced w (F.march u) ↔ F.balanced w u := by
  simp only [march,F.balance_turn,F.balance_back]

def delta : ℂ := (F.ω^2-1)*(F.e:ℂ)

theorem delta_ne : F.delta ≠ 0 := by
  apply mul_ne_zero _ (ofReal_ne_zero.mpr F.en)
  exact sub_ne_zero.mpr fun h => F.not_one (by linear_combination F.cyc - F.ω*h)

theorem march_apply (u : Iso) (z : ℂ) : F.march u z = u z+F.delta := by
  simp only [march,site_apply,IsometryEquiv.trans_apply,back_apply,swapConj_false,pow_one,delta]
  linear_combination (u z-F.c-F.e)*F.cyc

theorem occupied (u : Iso) (k : ℕ) (b : Bool) (h : F.q w u k b=true) :
    ‖u x-F.c‖ ≤ 1 + ‖F.g 0-F.c‖ := by
  simp only [q,present,decide_eq_true_eq] at h
  have hs := Q42.frame_disk (w.weak _ (w.image _ h (F.perm 0)))
  simp only [IsometryEquiv.trans_apply,F.single] at hs
  have hg : ‖F.site u k b x-F.g 0‖ ≤ 1 := by
    rw [← dist_eq_norm,← F.g.symm.dist_eq,IsometryEquiv.symm_apply_apply,dist_zero_right]
    exact hs
  have ht := dist_triangle (F.site u k b x) (F.g 0) (F.c:ℂ)
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at ht
  have he : ‖F.site u k b x-F.c‖=‖u x-F.c‖ := by
    rw [site_apply]
    cases b
    · simp [F.unit]
    · rw [swapConj_true,map_add,conj_ofReal,add_sub_cancel_left,norm_conj,norm_mul,norm_pow,F.unit,one_pow,one_mul]
  rw [he] at ht
  exact ht.trans (add_le_add_left hg _)

theorem outside (u : Iso) (h : 1+‖F.g 0-F.c‖ < ‖u x-F.c‖) : F.balanced w u := by
  have hf (i b) : F.q w u i b=false :=
    Bool.eq_false_iff.mpr (fun e => h.not_ge (F.occupied w u i b e))
  simp only [balanced,number,hf]


theorem balanced_all (u : Iso) : F.balanced w u := by
  have hp := norm_pos_iff.mpr F.delta_ne
  obtain ⟨n,hn⟩ := exists_nat_gt ((1+‖F.g 0-F.c‖+‖u x-F.c‖)/‖F.delta‖)
  have ht := (div_lt_iff₀ hp).mp hn
  have ha (j : ℕ) : F.balanced w (F.march^[j] u) ↔ F.balanced w u := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',F.balance_march,ih]
  have hb (j : ℕ) : (F.march^[j] u) x = u x + (j:ℂ)*F.delta := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',F.march_apply,ih,Nat.cast_succ]
      ring
  apply (ha n).mp
  apply F.outside
  rw [hb]
  have hh := norm_sub_le (u x+(n:ℂ)*F.delta-F.c) (u x-F.c)
  rw [sub_sub_sub_cancel_right,add_sub_cancel_left,norm_mul,norm_natCast] at hh
  linarith

theorem at_most (u : Iso) (b : Bool) : F.number w u b ≤ 1 := by
  have h (k) := F.law w (F.site u k false) b
  have hh (k) : (F.q w u ((k+1)%3) b).toNat + (F.q w u ((k+2)%3) b).toNat ≤ 1 := by
    have he := h k
    rw [q_shift,q_shift] at he
    have hx : (inside w (F.site u k false)).toNat ≤ 1 := by cases inside w (F.site u k false) <;> decide
    omega
  have h₁ := hh 0
  have h₂ := hh 1
  have h₃ := hh 2
  unfold number
  norm_num at h₁ h₂ h₃
  omega

end Model
end Hepta.Offset
