module
public import Hepta.OffStrip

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


def diff (u : Iso) (i : ℕ) : ℤ := (F.q w u i false).toNat - (F.q w u i true).toNat

theorem diff_sum (u : Iso) : F.diff w u 0+F.diff w u 1+F.diff w u 2=0 := by
  have hh := F.balanced_all w u
  unfold balanced number at hh
  unfold diff
  omega

theorem diff_move (u : Iso) (i : ℕ) :
    F.diff w u i=F.diff w (F.site u i false) 0 := by
  simp only [diff,q,site_add,add_zero]

theorem diff_back (u : Iso) :
    F.diff w (u.trans F.back) 0 = (if F.rev then -1 else 1)*F.diff w u 0 := by
  have hh := F.diff_sum w u
  have h₁ := F.law w u true
  have h₂ := F.law w u false
  unfold diff at *
  cases h : F.rev <;> simp only [h,Bool.false_xor,Bool.true_xor,Bool.not_true,
    Bool.not_false,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_mul] at h₁ h₂ ⊢ <;> omega

theorem all_here (u : Iso) (hn : F.diff w u 0≠0) : inside w u=true := by
  have hh := F.balanced_all w u
  have h₁ := F.law w u true
  have h₂ := F.law w u false
  unfold diff at hn
  unfold balanced number at hh
  cases h : inside w u
  · rw [h] at h₁ h₂
    simp only [Bool.toNat_false] at h₁ h₂
    omega
  rfl

theorem all_site (u : Iso) {i : ℕ} (hn : F.diff w u i≠0) (j : ℕ) :
    inside w (F.site u j false)=true := by
  by_cases he : j%3=i%3
  · rw [← F.site_mod u j,he,F.site_mod]
    apply F.all_here
    rwa [F.diff_move w u i] at hn
  have ha := F.law w (F.site u j false) false
  have hb := F.law w (F.site u j false) true
  simp only [q_shift] at ha hb
  have hk : (j+1)%3=i%3 ∨ (j+2)%3=i%3 := by omega
  unfold diff at hn
  cases h : inside w (F.site u j false)
  · rw [h] at ha hb
    simp only [Bool.toNat_false] at ha hb
    rcases hk with hk|hk <;> rw [hk] at ha hb <;>
      simp only [q,site_mod] at ha hb hn <;> omega
  rfl

def room := {z : ℂ | ∀ j : ℕ, (F.c:ℂ)+F.ω^j*z ∈ frame 7 1}

theorem room_convex : Convex ℝ F.room := by
  intro u hu v hv a b ha hb h k
  have ht := (convex_convexHull ℝ _) (hu k) (hv k) ha hb h
  simp only [real_smul] at ht ⊢
  have hh : (a:ℂ)+b=1 := by exact_mod_cast h
  rw [show (F.c:ℂ)+F.ω^k*((a:ℂ)*u+b*v) =
      (a:ℂ)*(F.c+F.ω^k*u)+b*(F.c+F.ω^k*v) by linear_combination -(F.c:ℂ)*hh]
  exact ht

theorem diff_room (u : Iso) {i : ℕ} (hn : F.diff w u i≠0) : u x-F.c∈F.room := by
  intro j
  have hh := F.all_site w u hn j
  simp only [inside,decide_eq_true_eq] at hh
  have h := w.weak _ hh
  rwa [F.site_apply,swapConj_false] at h

end Model
end Hepta.Offset
