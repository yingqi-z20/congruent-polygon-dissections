module
public import Hepta.DoubleFlank
public import Hepta.Rare

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

theorem double_part (hd : F.D.Double j) (b) : F.component j b = -1 := by
  have h := F.parts j b
  rw [F.D.sum_zero hd] at h
  have h₁ : swapConj b 0=0 := by cases b <;> simp
  rw [h₁] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem double_index (hd : F.D.Double j) : F.m ∣ j*6 := by
  have hx := F.sizes
  have hn (b : Bool) : F.count b ≠ 0 := by
    intro e
    have h := F.double_part hd b
    rw [F.component_null e] at h
    norm_num at h
  obtain ⟨b,hc⟩ : ∃ b, F.count b = 1 := by
    have := hn false
    have := hn true
    by_cases h : F.count false = 1
    · exact ⟨_,h⟩
    exact ⟨true,by omega⟩
  obtain ⟨i,hi⟩ := F.lone (j:=j) hc (by rw [F.double_part hd];simp)
  have h := F.six (F.eq_parts.mpr ((F.double_part hd false).trans (F.double_part hd true).symm))
  apply F.period_iff.mpr
  intro l
  rw [← F.flat.mp h l,F.flat.mp h i,show j*6=j*2*3 by omega,pow_mul,hi,one_pow]

/-- Every singular block of a normalized reflected layout has nullity one. -/
theorem simple (j) : ¬ F.D.Double j := by
  intro hd
  have e : 7 ∣ j := (by decide : Nat.Coprime 7 6).dvd_of_dvd_mul_right
    (F.L.seven_dvd_order.trans (F.double_index hd))
  obtain ⟨l,hl,he,h₁,h₂⟩ := F.D.double_flanking F.mpos (fun _ => rfl) F.realizes hd e
  exact F.no_triplet (F.D.double_sing hd) e hl he h₁ h₂

theorem pivot (hs : F.D.Sing j) : F.D.sumAt j true ≠ 0 := by
  intro z
  have e := (F.D.sing_iff j).mp hs
  rw [z,zero_mul,mul_eq_zero] at e
  exact F.simple j ⟨by rcases e with e|e; exact e; simpa using e,z⟩

end Hepta.Mirror.Frame

