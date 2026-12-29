module
public import Hepta.ResValue

@[expose] public section
namespace Hepta.Pack
open Complex
open scoped ComplexConjugate


/-- Values packed in 32-bit lanes. -/
def base : ℕ := 2^32
theorem basepos : 0 < base := by decide

def atPos (p i : ℕ) := p / base^i % base
def Bounded (p k : ℕ) := ∀ i, atPos p i ≤ k

@[simp] theorem low (p : ℕ) : atPos p 0 = p % base := by simp [atPos]
theorem drop (p i : ℕ) : atPos p (i+1) = atPos (p/base) i := by
  rw [atPos,atPos,Nat.div_div_eq_div_mul,pow_succ']

theorem Bounded.drop {p k : ℕ} (h : Bounded p k) : Bounded (p/base) k :=
  fun i => by rw [← Pack.drop]; exact h _

theorem at_sum {p q a b : ℕ} (hp : Bounded p a) (hq : Bounded q b)
    (h : a+b < base) (i : ℕ) : atPos (p+q) i = atPos p i + atPos q i := by
  induction i generalizing p q with
  | zero =>
    have ht := (Nat.add_le_add (hp 0) (hq 0)).trans_lt h
    simp only [low] at ht ⊢
    exact (Nat.add_mod p q base).trans (Nat.mod_eq_of_lt ht)
  | succ i ih =>
    have ht := (Nat.add_le_add (hp 0) (hq 0)).trans_lt h
    simp only [low] at ht
    have he : (p+q)/base = p/base+q/base := by
      have hr : p+q=p%base+q%base+base*(p/base+q/base) := by
        rw [mul_add,add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]
      rw [hr,Nat.add_mul_div_left _ _ basepos,Nat.div_eq_of_lt ht,zero_add]
    rw [drop,he,ih hp.drop hq.drop,drop,drop]

theorem Bounded.plus {p q a b : ℕ} (hp : Bounded p a) (hq : Bounded q b)
    (h : a+b < base) : Bounded (p+q) (a+b) := by
  intro i
  rw [at_sum hp hq h i]
  exact Nat.add_le_add (hp i) (hq i)

theorem at_times {p k a : ℕ} (hp : Bounded p a) (h : k*a < base) (i : ℕ) :
    atPos (k*p) i = k*atPos p i := by
  induction k generalizing i with
  | zero => simp [atPos]
  | succ k ih =>
    rw [Nat.succ_mul] at h ⊢
    have h₁ : k*a < base := by omega
    have h₂ : Bounded (k*p) (k*a) := by
      intro j
      rw [ih h₁]
      exact Nat.mul_le_mul_left k (hp j)
    rw [at_sum h₂ hp h,ih h₁,Nat.succ_mul]

theorem Bounded.times {p k a : ℕ} (hp : Bounded p a) (h : k*a < base) :
    Bounded (k*p) (k*a) := by
  intro i
  rw [at_times hp h]
  exact Nat.mul_le_mul_left k (hp i)

theorem at_power (j i : ℕ) : atPos (base^j) i = if i=j then 1 else 0 := by
  induction i generalizing j with
  | zero =>
    cases j
    · simp [base]
    · simp [pow_succ]
  | succ i ih =>
    rw [drop]
    cases j
    · simp [Nat.div_eq_of_lt (show 1 < base by decide),atPos]
    · rw [pow_succ',Nat.mul_div_cancel_left _ basepos,ih]
      simp

theorem bound_power (j : ℕ) : Bounded (base^j) 1 := by
  intro i
  rw [at_power]
  split <;> decide

def mask : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^26-1 + base*mask n

theorem mask_bound (n : ℕ) : Bounded (mask n) (2^26-1) := by
  induction n with
  | zero => simp [Bounded,atPos,mask]
  | succ n ih =>
    intro i
    cases i with
    | zero => rw [low,mask,Nat.add_mul_mod_self_left]; decide
    | succ i =>
      rw [drop,mask,Nat.add_mul_div_left _ _ basepos,
        Nat.div_eq_of_lt (show 2^26-1 < base by decide),zero_add]
      exact ih _

theorem masked {x n : ℕ} (h : x &&& mask n = x) : Bounded x (2^26-1) := by
  intro i
  have he (a : ℕ) : atPos a i = (a >>> (32*i)) % 2^32 := by
    rw [Nat.shiftRight_eq_div_pow,atPos,base,pow_mul]
  rw [← h,he,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
  exact Nat.and_le_right.trans (by rw [← he]; exact mask_bound _ _)

end Hepta.Pack

