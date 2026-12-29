module
public import Hepta.BowTrim

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub.Bar
open Complex Jet
open scoped ComplexConjugate

open Gr
variable {M : Hub} (B : M.Bar) {j k : ℕ}

open scoped Classical
open Bow

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}


theorem all_cases : ∀ (j k : Fin 4), Nat.testBit 0xffff (4*k.val+j.val)=true ∧
    (Nat.testBit 0x8000 (4*k.val+j.val)=true → j.val=3 ∧ k.val=3) := by decide +kernel

theorem mark_cases : ∀ (j k : Fin 4) (e : Bool) (i : Fin 5),
    Nat.testBit (markMask e i.val) (4*k.val+j.val)=true →
      demands (if e then k.val else j.val) i.val := by decide +kernel

theorem all_bit : Nat.testBit 0xffff B.idx=true :=
  (all_cases ⟨B.lo,by have := B.left.1;omega⟩ ⟨B.hi,by have := B.right.1;omega⟩).1

theorem last_bit (h : Nat.testBit 0x8000 B.idx=true) : B.lo=3 ∧ B.hi=3 :=
  (all_cases ⟨B.lo,by have := B.left.1;omega⟩ ⟨B.hi,by have := B.right.1;omega⟩).2 h

theorem use_bit {i : ℕ} {e : Bool} (h : Nat.testBit (markMask e i) B.idx=true) :
    demands (B.choice e) i := by
  by_cases hi : i<5
  · exact mark_cases ⟨B.lo,by have := B.left.1;omega⟩
      ⟨B.hi,by have := B.right.1;omega⟩ e ⟨i,hi⟩ h
  have hn : markMask e i=0 := by unfold markMask;split_ifs <;> omega
  rw [hn,Nat.zero_testBit] at h
  contradiction

theorem limit_bit {w : Box} (hw : w.Has B.angles) (h : (w.limit B.job).testBit B.idx=true) :
    False := by
  unfold Box.limit at h
  split at h
  next he =>
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at he
    have ⟨hl,hr⟩ := B.last_bit h
    have hh := (B.usual he.1.1).2.2.2.2.2.2 hl hr
    have ht : (-(fixed 2:ℤ):ℝ)<w.lo.q := by exact_mod_cast he.1.2
    have hu : (w.hi.q:ℝ)<fixed 2 := by exact_mod_cast he.2
    rw [exact_fixed] at ht
    rw [exact_fixed] at hu
    push_cast at ht hu
    have hq : Within w.lo.q w.hi.q B.q := hw.2.2
    have hb := mul_le_mul_of_nonneg_right hh scale_pos.le
    rw [abs_eq_max_neg] at hb
    rcases le_total B.q (-B.q) with ha|ha
    · rw [max_eq_right ha] at hb
      linarith only [ht,hb,hq.1]
    rw [max_eq_left ha] at hb
    linarith only [hu,hb,hq.2]
  simp at h

end Hepta.Mirror.Hub.Bar

