module
public import Hepta.ModelOps
public import Hepta.MacProof
public import Hepta.LineData

@[expose] public section
namespace Hepta.Pack
open Complex
open scoped ComplexConjugate


open High Q42

structure NumK where
  coeffs : List ℤ
  extra : ℕ := 0
  deriving DecidableEq

namespace NumK

def den (t : NumK) := t.extra+1

noncomputable def val (z : ℂ) (t : NumK) := zval z t.coeffs / (t.den:ℂ)

def evalH (N : ℕ) : List ℤ → Rad
  | [] => .lit 0
  | c::l => (.lit c : Rad).plus (.times N (.power N 1) (evalH N l))

def hi (N : ℕ) (t : NumK) : Rad := (evalH N t.coeffs).divide t.den

def evalL : List ℤ → ℤ
  | [] => 0
  | c::l => (c+3*evalL l)%43

def bot (t : NumK) : ℕ := ((evalL t.coeffs).toNat * (t.den%43)^41)%43

def legal (t : NumK) : Bool := t.den%43 != 0
def zero : NumK := ⟨[],0⟩
def one : NumK := ⟨[1],0⟩

variable {z : ℂ} (hz : IsPrimitiveRoot z 42)
include hz

theorem evalH_ok (N : ℕ) (l : List ℤ) : Rad.Ok z N (evalH N l) (zval z l) := by
  induction l with
  | nil => exact Rad.Ok.zero
  | cons c l ih =>
    rw [evalH,zval]
    apply (Rad.Ok.lit c).plus
    simpa only [pow_one] using (Rad.Ok.power hz 1).times ih

theorem hi_ok (N : ℕ) (t : NumK) : Rad.Ok z N (t.hi N) (t.val z) :=
  (evalH_ok hz _ _).divide (Nat.succ_ne_zero _)

omit hz in
theorem evalL_ok (z : ℂ) (l : List ℤ) : Red z (zval z l) (evalL l) := by
  induction l with
  | nil => simpa [evalL,zval] using Red.zero z
  | cons c l ih =>
    rw [evalL,zval,show (43:ℤ)=((43:ℕ):ℤ) by rfl,ZMod.intCast_mod _ 43,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    exact (Red.integer z c).add ((Red.gen z).mul ih)

omit hz in
theorem evalL_pos (l : List ℤ) : 0 ≤ evalL l := by
  cases l
  · rfl
  · exact Int.emod_nonneg _ (by decide)

theorem low_ok (t : NumK) (h : t.legal) : Red z (t.val z) t.bot := by
  have hh : (t.den:F) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
    exact bne_iff_ne.mp h
  have hi : (t.den:F)^41 = (t.den:F)⁻¹ := by
    apply mul_right_cancel₀ hh
    rw [← pow_succ,inv_mul_cancel₀ hh]
    exact (ZMod.pow_card_sub_one _).trans (ite_eq_left hh)
  have he : ((evalL t.coeffs).toNat:F)=(evalL t.coeffs:F) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (evalL_pos _)]
  rw [val,bot,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_mod,hi,he,div_eq_mul_inv]
  exact (evalL_ok z _).mul ((Red.natural z _).inv hz hh)

omit hz in
@[simp] theorem zero_val (z : ℂ) : zero.val z=0 := by simp [val,zero,zval]

omit hz in
@[simp] theorem one_val (z : ℂ) : one.val z=1 := by simp [val,one,zval,den]

end NumK
end Hepta.Pack

