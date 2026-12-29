module
public import Hepta.OffShift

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


def free (y : ℂ) := ∀ i < 3, y-F.d i ∈ F.room ∧ -y-F.d i ∈ F.room

theorem supported (u : Iso) {i : ℕ} (hi : i<3) (h : F.diff w u i≠0) :
    ∃ j < 3, j≠i ∧ F.free (u x-F.c+F.d j) := by
  obtain ⟨p,hp,h₀,h₁,h₂⟩ := potential (u:=F.charge w u 2) (F.compact w u 0) (F.compact w u 1) F.d_ne F.d_re
    (fun z => F.diff_sum w (F.place (x:=x) u z)) (F.charge_sum w u)
  have hf (y) (hy : p y≠0) : F.free y := by
    have hn : (F.d 2).re≠(F.d 0).re := by rw [F.d_re]; exact F.d_cross.symm
    have ha := hp.together hy hn (c:=F.d 1) (by linear_combination F.dsum)
      F.room_convex (fun z hz => F.charge_pair w u 1 z (by rw [h₁];exact sub_ne_zero.mpr hz))
    have hb := hp.together hy F.d_cross (c:=F.d 2) F.dsum F.room_convex
      (fun z hz => F.charge_pair w u 2 z (by rw [h₂];exact sub_ne_zero.mpr hz))
    intro i hi
    interval_cases i
    · exact hb.1
    · exact hb.2
    · exact ha.1
  let z := u x-F.c
  have hn : F.charge w u i z ≠ 0 := by rw [charge,show z=u x-F.c from rfl,F.place_self];exact h
  have solve {j k : ℕ} (hj : j<3) (hk : k<3) (hj' : j≠i) (hk' : k≠i)
      (ht : p (z+F.d j)-p (z+F.d k)≠0) : ∃ j < 3, j≠i ∧ F.free (u x-F.c+F.d j) := by
    by_cases hz : p (z+F.d j)=0
    · exact ⟨k,hk,hk',hf _ (fun he => ht (by rw [he,hz,sub_zero]))⟩
    exact ⟨j,hj,hj',hf _ hz⟩
  interval_cases i
  · rw [h₀] at hn
    exact solve (j:=1) (k:=2) (by decide) (by decide) (by decide) (by decide) hn
  · rw [h₁] at hn
    exact solve (j:=2) (k:=0) (by decide) (by decide) (by decide) (by decide) hn
  · rw [h₂] at hn
    exact solve (j:=0) (k:=1) (by decide) (by decide) (by decide) (by decide) hn

end Model
end Hepta.Offset
