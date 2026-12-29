module
public import Hepta.IntegerWave

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

def peg (b : Bool) (i : Fin F.q) := F.u 0 ^ i.val * if b then F.step else 1

theorem peg_period (b i) : (F.peg b i)^F.m=1 := by
  have hd : F.step^F.m=1 := by
    obtain ⟨k,hk⟩ := F.hm
    rw [hk,pow_mul,F.step_period,one_pow]
  cases b <;> simp [peg,mul_pow,pow_right_comm (F.u 0) (Fin.val i) F.m,F.u_pow,hd]

theorem peg_h (b i) : (F.peg b i)^F.h = (F.u 0^F.h)^i.val := by
  cases b <;> simp [peg,mul_pow,pow_right_comm (F.u 0) (Fin.val i) F.h,F.step_period]

theorem peg_diff {b c : Bool} {i j : Fin F.q} (hn : i≠j) :
    (F.peg b i)^F.h ≠ (F.peg c j)^F.h := by
  rw [F.peg_h,F.peg_h]
  exact fun e => hn (Fin.ext ((IsPrimitiveRoot.orderOf (F.u 0^F.h)).pow_inj i.isLt j.isLt e))

def pin (i : Bool × Fin F.q) : Deck F.m :=
  (false, ⟨F.peg i.1 i.2,F.peg_period _ _⟩)

def unitWave (i : Bool × Fin F.q) (y : Circle) :=
  if i.1 then F.wave (F.peg false i.2) y else - F.wave (F.peg true i.2) y

theorem unit_signal (i) : F.Signal (F.unitWave i) := by
  rcases i with ⟨_|_,j⟩
  · intro b c l x
    simp only [unitWave,Bool.false_eq_true,↓reduceIte,sum_neg_distrib]
    exact congrArg Neg.neg (F.wave_signal _ b c l x)
  exact F.wave_signal _

theorem unit_value (i j : Bool × Fin F.q) :
    F.unitWave i (F.pin j).2.val = if i=j then 1 else 0 := by
  obtain ⟨b,i⟩ := i
  obtain ⟨c,j⟩ := j
  by_cases h : j=i
  · subst j
    have ht : F.peg true i / F.peg false i = F.step := by simp [peg]
    have hs : F.peg false i / F.peg true i = F.step⁻¹ := by rw [← inv_div,ht]
    cases b <;> cases c <;>
      simp [unitWave,pin,wave,F.peg_h,ht,hs,inv_pow,show F.step^F.r=F.tone from rfl,Sixth.diagonal F.tone_nz,
        Sixth.diagonal_inv F.tone_nz]
  simp [unitWave,pin,wave,F.peg_diff h,Ne.symm h]

end Hepta.Mirror.Frame

