module

public import Rounding.Basic

@[expose] public section

/-! Integer exponent arithmetic for one batch. The last five conditions
are the strict savings on the five summands of the price estimate. -/

namespace Rounding.Growth

structure Degrees (d k b m l : ℕ) : Prop where
  kpos : 1 ≤ k
  bpos : 1 ≤ b
  mpos : 1 ≤ m
  width : m+3 < k
  radius : b < k
  next : m < b
  back : k+1 < l
  segment : d*k + l + 2 < 2*(d*b)
  returnPath : d*k + k + 3 < d*b + l
  packed : d*k + m + 2 < d*b + b
  repair : d*k + 2 < d*b + k
  fringe : (d-1)*k + (m+3) + 2 < d*b

/-- A geometric decrease in the deficit g of the averaging radius
leaves enough room for all the inequalities simultaneously. -/
theorem degrees {d k g : ℕ} (hd : 2 ≤ d) (hg : 1 ≤ g)
    (hk : 100*(d+10)*g ≤ k) :
    Degrees d k (k-g) (k-(d+10)*g+1) (k+2*(d*g)+4) := by
  have h₀ : (d+10)*g = d*g + 10*g := by ring
  have h₁ : 100*(d*g) + 1000*g ≤ k := by
    rw [← show 100*(d+10)*g = 100*(d*g) + 1000*g by ring]
    exact hk
  have hh : 2*k ≤ d*k := Nat.mul_le_mul_right _ hd
  have h₂ : d*(k-g) + d*g = d*k := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  have h₃ : (d-1)*k + k = d*k := by
    rw [← Nat.succ_mul,show (d-1).succ = d by omega]
  constructor <;> omega

end Rounding.Growth
