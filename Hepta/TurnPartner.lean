module
public import Hepta.OffsetKernel

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

/-- Exchanging the two mirror partners by conjugating the prototype. -/
def exchange : Frame where
  L := (F.L.rebase conjLIE.toIsometryEquiv).reindexTurn
    (Equiv.swap 0 1) (one_pow 7 : (1:Circle)^7=1)
  P i := ⟨!(F.P i).rev,(F.P i).u,(F.P i).t⟩
  fit := by
    intro i z
    rw [Layout.reindex_apply,Circle.coe_one,one_mul]
    change _ = F.L.f (Equiv.swap 0 1 i) (conj z)
    rw [← F.fit]
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp [one,flip,Placement.atPt]
    · rw [show (0:Fin 4).succ = 1 from rfl];simp [one,flip,Placement.atPt]
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by fin_cases k <;> decide),pack_more,pack_more]
    cases h : (F.P k).rev <;> simp [Placement.atPt,h]

theorem exchange_sign (i) : (F.exchange.P i).rev = (!(F.P i).rev) := rfl

theorem exchange_u (i) : F.exchange.u i = (F.u i)⁻¹ := by
  cases h : (F.P i).rev <;> simp [u,Placement.alignedU,exchange,h]

theorem exchange_m : F.exchange.m=F.m := by
  have he (k) : F.exchange.m ∣ k ↔ F.m ∣ k := by
    simp [F.exchange.period_iff,F.period_iff,F.exchange_u]
  exact Nat.dvd_antisymm ((he _).mpr dvd_rfl) ((he _).mp dvd_rfl)

theorem exchange_h : F.exchange.h=F.h := by
  have he (k) : F.exchange.h ∣ k ↔ F.h ∣ k := by
    simp [F.exchange.flat,F.flat,F.exchange_u]
  exact Nat.dvd_antisymm ((he _).mpr dvd_rfl) ((he _).mp dvd_rfl)

def straight : Prop := ∀ i, (F.P i).rev=false

theorem straight.uniform {F : Frame} (hs : F.straight) : F.unified :=
  fun i => (hs i).trans (hs _).symm

theorem direct_form (h : F.unified) :
    ∃ G : Frame, G.straight ∧ G.m=F.m ∧ G.h=F.h := by
  cases e : (F.P 0).rev
  · exact ⟨F,fun i => (h i).trans e,rfl,rfl⟩
  exact ⟨F.exchange,fun i => by rw [F.exchange_sign,h i,e];rfl,F.exchange_m,F.exchange_h⟩

end Hepta.Mirror.Frame

