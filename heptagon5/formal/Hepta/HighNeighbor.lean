module
public import Hepta.HighAmplitude

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

variable {u w y : ℕ → Duo} {T : Submodule ℂ (Profile M.F.m)}

def neighbor (j : ℕ) (b : Bool) := if b then j-1 else j+1

def lockedAt (j : ℕ) (b : Bool) :=
  M.power j * (swapConj b M.t-M.c) =
    conj (M.power j) * M.ratio j * (swapConj (!b) M.t-M.c)

theorem lock_signal (hs : M.Signal T j) {b : Bool}
    (hw : ∀ v ∈ T, pick (neighbor j b) v=0) : M.lockedAt j b := by
  obtain ⟨ha,f,v,r,hv,hc,hn,_,ht,_⟩ := hs
  have hz : M.D.term j 0 0 (pick j f) = 0 := hv.zero j
  have h₀ (i p q) : M.D.term i p q 0 = 0 := by
    rw [M.D.as_panel M.axis,map_zero]
  have he := hw v ht
  cases b
  · have h₁ : pick (j+2) f = 0 := hc _ (M.F.gap M.high ha (by decide) (by decide))
    change pick (j+1) v = 0 at he
    have h := hv.one j
    simp only [he,h₁,h₀,add_zero,zero_add] at h
    simpa [lockedAt] using M.locked ha hn hz h
  · have hj := M.F.away M.high ha
    have h₁ : pick (j-2) f = 0 := hc _ fun h =>
      M.F.gap M.high h (k:=2) (by decide) (by decide) (by rwa [Nat.sub_add_cancel hj])
    change pick (j-1) v = 0 at he
    have h := hv.one (j-2)
    simp only [Nat.sub_add_cancel hj,show j-2+1=j-1 by omega,he,h₁,h₀,zero_add] at h
    simpa [lockedAt] using M.locked ha hn hz h

theorem mixed_lock {b : Bool} (he : M.lockedAt j b) :
    M.power j * (swapConj b M.t-M.c) = (swapConj (!b) M.t-M.c) := by
  have hu := M.unit j
  unfold lockedAt ratio at he
  cases hr : M.rev
  · rw [hr,ite_eq_right (by decide)] at he
    have hx : swapConj b M.t=swapConj (!b) M.t := by
      apply mul_left_cancel₀ (M.power_ne j)
      linear_combination he + M.power j * (swapConj (!b) M.t - M.c) * hu
    cases b
    · exact (M.direct_shift hr hx).elim
    exact (M.direct_shift hr hx.symm).elim
  rw [hr,ite_eq_left rfl,mul_comm (conj _),hu,one_mul] at he
  exact he

theorem lock_unique {b : Bool} (he : M.lockedAt j b) (hf : M.lockedAt k b) :
    M.power j = M.power k := by
  have hn : M.t ≠ M.c := by
    cases hr : M.rev
    · intro h
      apply M.direct_shift hr
      rw [h,conj_ofReal]
    exact M.mixed_shift hr
  have hu : swapConj b M.t-M.c ≠ 0 := by
    apply sub_ne_zero.mpr
    cases b
    · exact hn
    intro h
    apply hn
    simpa using congrArg (starRingEnd ℂ) h
  exact mul_right_cancel₀ hu ((M.mixed_lock he).trans (M.mixed_lock hf).symm)

end Hepta.Mirror.Hub

