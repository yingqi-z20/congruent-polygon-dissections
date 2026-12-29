module
public import Hepta.HexFan

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Petal


/-- Real offset model. The map g sends the prototype to the point whose two
    rotations through 120 and 240 degrees are used in the tiling. -/
structure Model (L : Layout 7) where
  c : ℝ
  e : ℝ
  en : e ≠ 0
  ω : ℂ
  unit : ‖ω‖ = 1
  rel : ω^2+ω+1=0
  g : Iso
  rev : Bool
  perm : Fin 5 ≃ Fin 5
  single : ∀ x, L.f (perm 0) x = x
  paired : ∀ x, L.f (perm 1) x = conj x
  before : ∀ x, L.f (perm 2) x = c + ω^2*(g x-c)
  after : ∀ x, L.f (perm 3) x = c + ω*(g x-c)
  middle : ∀ x, L.f (perm 4) x = swapConj rev (c + e - (g x-c))

namespace Model
variable {L : Layout 7} (F : Model L)

theorem cyc : F.ω^3=1 := by linear_combination (F.ω-1)*F.rel
theorem not_one : F.ω≠1 := by
  intro he
  have := F.rel
  rw [he] at this
  norm_num at this

theorem revω : conj F.ω = F.ω^2 := by
  apply mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [F.unit];exact one_ne_zero))
  rw [mul_conj',F.unit,←pow_succ',F.cyc]
  norm_num

def other : Model L where
  c := F.c
  e := F.e
  en := F.en
  ω := conj F.ω
  unit := by rw [norm_conj,F.unit]
  rel := by rw [← map_pow,← map_add,← map_one (conj:ℂ →+* ℂ),← map_add,F.rel,map_zero]
  g := F.g
  rev := F.rev
  perm := (Equiv.swap 2 3).trans F.perm
  single := F.single
  paired := F.paired
  before x := by
    change L.f (F.perm 3) x=_
    rw [F.after,← map_pow,← F.revω,conj_conj]
  after x := by
    change L.f (F.perm 2) x=_
    rw [F.before,F.revω]
  middle := F.middle

def wheel (k : ℕ) : Iso := around F.c (u:=F.ω^k) (by rw [norm_pow,F.unit,one_pow])
def site (u : Iso) (k : ℕ) (b : Bool) := (u.trans (F.wheel k)).trans (mirror b)
def back : Iso := (around F.c (u:=-1) (by simp)).trans (IsometryEquiv.addLeft (F.e:ℂ))

theorem site_apply (u : Iso) (k : ℕ) (b : Bool) (z : ℂ) :
    F.site u k b z = swapConj b (F.c+F.ω^k*(u z-F.c)) := by
  simp only [site,wheel,IsometryEquiv.trans_apply,mirror_apply,around_apply]

theorem back_apply (z : ℂ) : F.back z=F.c+F.e-(z-F.c) := by
  change (F.e:ℂ) + around F.c (u:=-1) (by simp) z = _
  rw [around_apply]
  ring

theorem back_back (u : Iso) : (u.trans F.back).trans F.back = u := by
  ext z : 1
  rw [IsometryEquiv.trans_apply,IsometryEquiv.trans_apply,F.back_apply,F.back_apply]
  ring

@[simp] theorem site_zero (u : Iso) : F.site u 0 false = u := by
  ext x : 1
  rw [site_apply,swapConj_false,pow_zero,one_mul,add_sub_cancel]

theorem site_add (u : Iso) (k j : ℕ) (b : Bool) :
    F.site (F.site u k false) j b = F.site u (k+j) b := by
  ext z : 1
  simp only [site_apply,swapConj_false,add_sub_cancel_left,pow_add,mul_comm (F.ω^k) (F.ω^j),
    mul_assoc]

theorem site_mod (u : Iso) (k : ℕ) (b : Bool) :
    F.site u (k%3) b = F.site u k b := by
  ext z : 1
  rw [site_apply,site_apply,pow_mod_eq F.cyc]

end Model
end Hepta.Offset
