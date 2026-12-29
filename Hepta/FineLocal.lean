module
public import Hepta.FineBits

@[expose] public section
namespace Hepta.Fine
open Petal

def blocked (n : ℕ) (b : Bits) (z : Info) :=
  z.conflict != 0 || select b true n z.occupied (select b false (2*n) z.q b.all) == 0

variable {z : Info} {n : ℕ} {s : State} {b : Bits}

theorem occupied {y : ℕ} (h : z.Holds n s) (hy : Info.Compatible s n y) :
    z.occupied.Fits n y.testBit := by
  have he := h.occ hy
  rw [Mask.accepts,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at he
  intro i
  have h₁ := congrArg (fun a : ℕ => a.testBit i) he.1
  have h₂ := congrArg (fun a : ℕ => a.testBit i) he.2
  simp only [Nat.testBit_and,Nat.zero_testBit] at h₁ h₂
  constructor
  · intro hh
    rw [hh,Bool.and_true] at h₁
    rw [Info.occupied,Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true] at hh
    exact ⟨((h.2.2.2 i).1 hh.1.1).1,h₁⟩
  intro hh
  rw [hh,Bool.and_true] at h₂
  rw [Info.occupied,Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true] at hh
  exact ⟨by have := h.2.2.2 i;have := h.2.2.1 i;have := h.2.1 i;grind,h₂⟩

theorem local_sound (hv : Valid n b) (hs : Law n s) (hz : z.Holds n s)
    (h : blocked n b z) : False := by
  obtain ⟨r,hr,hq,hy⟩ := hs.entry (complete n)
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr
  have hb : b.all.testBit i := by rw [hv.1,full,column_bit _ hi]
  have ha : (select b false (2*n) z.q b.all).testBit i := by
    apply selected hb hb hz.1
    intro j hj
    rw [hv.2.1 _ hj,column,column_bit _ hi]
    exact hq _ hj
  have hh : (select b true n z.occupied (select b false (2*n) z.q b.all)).testBit i := by
    apply selected ha hb (occupied hz hy)
    intro j hj
    rw [hv.2.2 _ hj,column,column_bit _ hi]
    rfl
  rw [blocked,hz.none hy,bne_self_eq_false,Bool.false_or,beq_iff_eq] at h
  rw [h,Nat.zero_testBit] at hh
  contradiction

end Hepta.Fine
