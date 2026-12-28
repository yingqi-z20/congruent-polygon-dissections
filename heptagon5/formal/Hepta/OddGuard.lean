module
public import Hepta.Order84

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Num

theorem centered : F.D.Centered := by
  rintro (_|_)
  · exact ⟨0,mem_part.mpr rfl,by rw [F.values,g,pack_zero];rfl⟩
  exact ⟨1,mem_part.mpr rfl,by rw [F.values,g,pack_one];rfl⟩

theorem other (c : Bool) (h : 2 ≤ (part F.g c).card) :
    ∃ i, (F.P i).rev=c := by
  by_contra! hn
  have e (i : Fin 5) (hi : i ∈ part F.g c) : i = if c then 1 else 0 := by
    revert hi
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · cases c <;> simp [g,one]
    · rw [show (0:Fin 4).succ = 1 from rfl]
      cases c <;> simp [g,flip]
    simp [g,hn]
  have hs : part F.g c ⊆ {if c then 1 else 0} := fun i hi => mem_singleton.mpr (e i hi)
  have := card_le_card hs
  rw [card_singleton] at this
  omega

theorem freeze {b} (hc : 2 ≤ (part F.g b).card)
    (ht : SamePower (part F.g b) (raise F.D.values j) 14) (hd : F.h ∣ j*14) :
    F.m ∣ j*14 := by
  obtain ⟨i,hi⟩ := F.other b hc
  have hw := F.D.centered_pow F.centered ht i.succ.succ (by simp [g,hi])
  rw [F.values,← pow_mul,← Circle.coe_pow,← Circle.coe_one,Circle.coe_inj] at hw
  simp only [g,pack_more] at hw
  have hx : F.u i^(j*14) = 1 := by
    cases hr : (F.P i).rev <;> simp [u,Placement.alignedU,hr,hw]
  apply F.period_iff.mpr
  intro a
  rw [← F.flat.mp hd a,F.flat.mp hd i,hx]

theorem no_flat_peak (hs : F.D.Sing j) (hn : ¬F.D.Sing (7*j)) : ¬F.h ∣ j*14 := by
  intro hd
  obtain ⟨b,hb⟩ := larger F.realizes
  have htt := part_card F.g b
  have he := F.D.exact_spike F.realizes F.fit rfl hb hs hn
  have h₀ : ¬F.m ∣ j*14 := by
    rw [← at_dvd F.mpos]
    rcases he with ⟨e,_⟩|⟨e,_⟩ <;> rw [e] <;> decide
  rcases (F.D.spike hb F.fit rfl hs).resolve_left hn with ⟨hb',hsp⟩
  rcases hsp with ⟨_,ht,_⟩|⟨_,ht,_⟩
  · exact h₀ (F.freeze (b:=!b) (by omega) ht hd)
  exact h₀ (F.freeze (b:=b) (by omega) (ht.mul 2) hd)

end Hepta.Mirror.Frame

