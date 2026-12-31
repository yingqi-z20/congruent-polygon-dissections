module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Int.Basic

/-!
Signed integers as differences of two natural numbers.

All certificate computations that the kernel evaluates use only the `Nat`
primitives, which the kernel evaluates on literals with GMP arithmetic.
`val` gives the intended integer.
-/

@[expose] public section

namespace Existence

/-- `⟨p, n⟩` stands for the integer `p - n`. -/
structure SZ where
  p : Nat
  n : Nat

namespace SZ

def val (x : SZ) : ℤ := (x.p : ℤ) - (x.n : ℤ)

def ofNat (k : Nat) : SZ := ⟨k, 0⟩
def ofNeg (k : Nat) : SZ := ⟨0, k⟩
def zero : SZ := ⟨0, 0⟩

@[inline] def add (x y : SZ) : SZ := ⟨Nat.add x.p y.p, Nat.add x.n y.n⟩
@[inline] def sub (x y : SZ) : SZ := ⟨Nat.add x.p y.n, Nat.add x.n y.p⟩
@[inline] def neg (x : SZ) : SZ := ⟨x.n, x.p⟩
@[inline] def smul (k : Nat) (x : SZ) : SZ := ⟨Nat.mul k x.p, Nat.mul k x.n⟩
@[inline] def mul (x y : SZ) : SZ :=
  ⟨Nat.add (Nat.mul x.p y.p) (Nat.mul x.n y.n), Nat.add (Nat.mul x.p y.n) (Nat.mul x.n y.p)⟩
/-- Equality of the represented integers. -/
@[inline] def beq (x y : SZ) : Bool := Nat.beq (Nat.add x.p y.n) (Nat.add y.p x.n)
/-- Strict order of the represented integers. -/
@[inline] def blt (x y : SZ) : Bool := Nat.blt (Nat.add x.p y.n) (Nat.add y.p x.n)
@[inline] def ble (x y : SZ) : Bool := Nat.ble (Nat.add x.p y.n) (Nat.add y.p x.n)
@[inline] def isZero (x : SZ) : Bool := Nat.beq x.p x.n
@[inline] def isPos (x : SZ) : Bool := Nat.blt x.n x.p
@[inline] def isNeg (x : SZ) : Bool := Nat.blt x.p x.n
/-- The absolute value of the represented integer. -/
@[inline] def natAbs (x : SZ) : Nat :=
  if Nat.blt x.p x.n then Nat.sub x.n x.p else Nat.sub x.p x.n
/-- Same integer, with one coordinate zero. -/
@[inline] def norm (x : SZ) : SZ :=
  if Nat.blt x.p x.n then ⟨0, Nat.sub x.n x.p⟩ else ⟨Nat.sub x.p x.n, 0⟩

@[simp] theorem val_mk (p n : Nat) : val ⟨p, n⟩ = (p : ℤ) - n := rfl
@[simp] theorem val_ofNat (k : Nat) : (ofNat k).val = k := by simp [ofNat, val]
@[simp] theorem val_ofNeg (k : Nat) : (ofNeg k).val = -k := by simp [ofNeg, val]
@[simp] theorem val_zero : zero.val = 0 := by simp [zero, val]
@[simp] theorem val_add (x y : SZ) : (add x y).val = x.val + y.val := by
  simp only [add, val, Nat.add_eq]; push_cast; ring
@[simp] theorem val_sub (x y : SZ) : (sub x y).val = x.val - y.val := by
  simp only [sub, val, Nat.add_eq]; push_cast; ring
@[simp] theorem val_neg (x : SZ) : (neg x).val = -x.val := by
  simp only [neg, val]; ring
@[simp] theorem val_smul (k : Nat) (x : SZ) : (smul k x).val = k * x.val := by
  simp only [smul, val, Nat.mul_eq]; push_cast; ring
@[simp] theorem val_mul (x y : SZ) : (mul x y).val = x.val * y.val := by
  simp only [mul, val, Nat.add_eq, Nat.mul_eq]; push_cast; ring

theorem beq_iff (x y : SZ) : beq x y = true ↔ x.val = y.val := by
  simp only [beq, val, Nat.add_eq, Nat.beq_eq]
  omega

theorem blt_iff (x y : SZ) : blt x y = true ↔ x.val < y.val := by
  simp only [blt, val, Nat.add_eq, Nat.blt_eq]
  omega

theorem ble_iff (x y : SZ) : ble x y = true ↔ x.val ≤ y.val := by
  simp only [ble, val, Nat.add_eq, Nat.ble_eq]
  omega

theorem isZero_iff (x : SZ) : isZero x = true ↔ x.val = 0 := by
  simp only [isZero, val, Nat.beq_eq]
  omega

theorem isPos_iff (x : SZ) : isPos x = true ↔ 0 < x.val := by
  simp only [isPos, val, Nat.blt_eq]
  omega

theorem isNeg_iff (x : SZ) : isNeg x = true ↔ x.val < 0 := by
  simp only [isNeg, val, Nat.blt_eq]
  omega

@[simp] theorem natAbs_eq (x : SZ) : (natAbs x : ℤ) = |x.val| := by
  unfold natAbs val
  split
  · rename_i h
    simp only [Nat.blt_eq] at h
    rw [abs_of_neg (by omega)]
    push_cast [Nat.sub_eq, Nat.cast_sub h.le]
    ring
  · rename_i h
    simp only [Nat.blt_eq, not_lt] at h
    rw [abs_of_nonneg (by omega)]
    push_cast [Nat.sub_eq, Nat.cast_sub h]
    ring

@[simp] theorem val_norm (x : SZ) : (norm x).val = x.val := by
  unfold norm val
  split
  · rename_i h
    simp only [Nat.blt_eq] at h
    push_cast [Nat.sub_eq, Nat.cast_sub h.le]
    ring
  · rename_i h
    simp only [Nat.blt_eq, not_lt] at h
    push_cast [Nat.sub_eq, Nat.cast_sub h]
    ring

end SZ
end Existence
