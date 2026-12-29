module
public import Hepta.PackRows
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section
namespace Hepta.Pack
open Complex
open scoped ComplexConjugate


/-- A multiplicative index for the six translation variables. -/
def variableKey : Fin 6 → ℕ := ![2,3,5,7,11,13]

theorem key_prime (i : Fin 6) : Nat.Prime (variableKey i) := by
  fin_cases i <;> decide +kernel

theorem key_ne (i : Fin 6) : variableKey i ≠ 0 := (key_prime i).ne_zero

theorem key_div (i j : Fin 6) (h : i≠j) : ¬ variableKey i ∣ variableKey j := by
  have ht : ∀ i j : Fin 6, i≠j → ¬ variableKey i ∣ variableKey j := by decide +kernel
  exact ht i j h

noncomputable def mon {R : Type*} [CommMonoid R] (x : Fin 6 → R) (w : ℕ) :=
  ∏ i, x i ^ multiplicity (variableKey i) w

variable {R : Type*} [CommMonoid R] (x : Fin 6 → R)

@[simp] theorem mon_unit : mon x 1 = 1 := by
  have h (i : Fin 6) : multiplicity (variableKey i) 1 = 0 :=
    multiplicity_eq_zero_of_not_dvd (by
      intro hi
      exact (key_prime i).ne_one (Nat.eq_one_of_dvd_one hi))
  simp [mon,h]

@[simp] theorem mon_key (i : Fin 6) : mon x (variableKey i) = x i := by
  rw [mon,Finset.prod_eq_single i]
  · rw [Nat.multiplicity_self (key_prime i).one_lt,pow_one]
  · exact fun j _ h => by rw [multiplicity_eq_zero_of_not_dvd (key_div j i h),pow_zero]
  · simp

theorem mon_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    mon x (a*b) = mon x a * mon x b := by
  unfold mon
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  let : Fact (Nat.Prime (variableKey i)) := ⟨key_prime i⟩
  rw [Nat.multiplicity_mul ha hb,pow_add]

theorem mon_pow {a : ℕ} (ha : a ≠ 0) (k : ℕ) : mon x (a^k) = mon x a ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,mon_mul x (pow_ne_zero k ha) ha,ih,pow_succ]

end Hepta.Pack

