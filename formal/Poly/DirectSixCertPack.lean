module

public import Poly.DirectSixCertMono

@[expose] public section

/-! A word stores the coefficients of sixteen different identities.
For the matrix product each byte is widened to 32 bits. The bound
on the sums below makes the sixteen computations independent. -/
namespace Poly.DirectSix.Series.Certificate
open Finset

def slot (i l : Fin 4) : Fin 16 := ⟨4*i.val + l.val,by omega⟩

def byte (c : ℕ) (h : Fin 16) : ℕ := (c >>> (8*h.val)) % 256
def radix : ℕ := 2^32
def lane (c i : ℕ) : ℕ := (c >>> (32*i)) % radix

def pack {n : ℕ} (f : Fin n → ℕ) := ∑ i, f i * radix^i.val

def widen (c : ℕ) := pack (byte c)

private theorem pack_succ {n : ℕ} (f : Fin (n+1) → ℕ) :
    pack f = f 0 + radix * pack (fun j : Fin n => f j.succ) := by
  rw [pack,Fin.sum_univ_succ,pack,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ']
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem lane_pack {n : ℕ} (f : Fin n → ℕ) (hf : ∀ i, f i < radix) (i : Fin n) :
    lane (pack f) i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [pack_succ]
    cases i using Fin.cases with
    | zero =>
      simp only [lane,Fin.val_zero,mul_zero,Nat.shiftRight_zero,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf _)]
    | succ i =>
      have he := ih (fun j => f j.succ) (fun j => hf j.succ) i
      rw [lane,Nat.shiftRight_eq_div_pow] at he
      rw [lane,Fin.val_succ,Nat.shiftRight_eq_div_pow,mul_add,mul_one,add_comm (32*i.val),
        pow_add,show (2:ℕ)^32 = radix from rfl,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0 < radix),
        Nat.div_eq_of_lt (hf 0),zero_add]
      exact he

theorem byte_lt (c : ℕ) (h : Fin 16) : byte c h ≤ 255 := by
  have hh := Nat.mod_lt (c >>> (8*h.val)) (by decide : 0 < 256)
  unfold byte
  omega

end Poly.DirectSix.Series.Certificate
