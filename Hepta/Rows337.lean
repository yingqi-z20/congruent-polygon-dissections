module
public import Hepta.Red337
public import Hepta.PackDigits

@[expose] public section
namespace Hepta.Q84
open Complex
open scoped ComplexConjugate
open Pack hiding mask masked mask_bound

def mask : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^23-1 + base*mask n

theorem mask_bound (n : ℕ) : Bounded (mask n) (2^23-1) := by
  induction n with
  | zero => simp [Bounded,atPos,mask]
  | succ n ih =>
    intro i
    cases i with
    | zero => rw [low,mask,Nat.add_mul_mod_self_left]; decide
    | succ i =>
      rw [drop,mask,Nat.add_mul_div_left _ _ basepos,
        Nat.div_eq_of_lt (show 2^23-1 < base by decide),zero_add]
      exact ih _

theorem masked {x n : ℕ} (h : x &&& mask n = x) : Bounded x (2^23-1) := by
  intro i
  have he (a : ℕ) : atPos a i = (a >>> (32*i)) % 2^32 := by
    rw [Nat.shiftRight_eq_div_pow,atPos,base,pow_mul]
  rw [← h,he,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
  exact Nat.and_le_right.trans (by rw [← he]; exact mask_bound _ _)




/-- A row taking a specified value on x, with a certified packed specialization. -/
def Row {n : ℕ} (z : ℂ) (x : Fin n → ℂ) (p : ℕ) (a : ℂ) : Prop :=
  ∃ r : Fin n → ℂ, (∀ j : Fin n, Red z (r j) (atPos p j.val)) ∧ ∑ j, r j*x j = a

namespace Row
variable {n : ℕ} {z a b : ℂ} {x : Fin n → ℂ} {p q A B k : ℕ}

theorem zero (z : ℂ) (x : Fin n → ℂ) : Row z x 0 0 := by
  refine ⟨fun _ => 0,fun j => ?_,by simp⟩
  simpa [atPos] using Red.zero z

theorem unit (z : ℂ) (x : Fin n → ℂ) (i : Fin n) :
    Row z x (base^i.val) (x i) := by
  refine ⟨fun j => if j=i then 1 else 0,fun j => ?_,by simp⟩
  simp only [at_power,Fin.val_eq_val]
  split
  · simpa using Red.one z
  · simpa using Red.zero z

theorem add (h : Row z x p a) (g : Row z x q b)
    (hp : Bounded p A) (hq : Bounded q B) (hl : A+B < base) : Row z x (p+q) (a+b) := by
  obtain ⟨r,hr,rfl⟩ := h
  obtain ⟨s,hs,rfl⟩ := g
  refine ⟨fun j => r j+s j,fun j => ?_,by simp [add_mul,Finset.sum_add_distrib]⟩
  rw [at_sum hp hq hl,Nat.cast_add]
  exact (hr _).add (hs _)

theorem mul (h : Row z x p a) (g : Red z b k)
    (hp : Bounded p A) (hl : k*A < base) : Row z x (k*p) (b*a) := by
  obtain ⟨r,hr,rfl⟩ := h
  refine ⟨fun j => b*r j,fun j => ?_,by simp [mul_assoc,Finset.mul_sum]⟩
  rw [at_times hp hl,Nat.cast_mul]
  exact g.mul (hr _)

end Row

/-- Nine bits per multiplier. This covers all residues modulo 337. -/
def combine : List ℕ → ℕ → ℕ
  | [],_ => 0
  | p::l,k => (k%512)*p + combine l (k/512)

def unitTest (n i p : ℕ) : Bool :=
  let r := (p-base^i)/337
  (r &&& mask n == r) && (p == base^i + 337*r)

def full (n : ℕ) (rows coeff : List ℕ) : Bool :=
  decide (rows.length ≤ 128) && decide (n ≤ coeff.length) &&
    ((coeff.zipIdx).all fun a => unitTest n a.2 (combine rows a.1))

theorem combine_ok {n : ℕ} {z : ℂ} {x : Fin n → ℂ} {l : List ℕ}
    (h : ∀ p ∈ l, Row z x p 0 ∧ Bounded p 65535) (hl : l.length ≤ 128) (k : ℕ) :
    Row z x (combine l k) 0 ∧ Bounded (combine l k) (l.length*(511*65535)) := by
  induction l generalizing k with
  | nil => exact ⟨Row.zero z x,by simp [combine,Bounded,atPos]⟩
  | cons p l ih =>
    obtain ⟨h₁,h₂⟩ := h p (by simp)
    obtain ⟨h₃,h₄⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
      (by simp at hl; omega) (k/512)
    have h₅ : k%512*65535 < base := by unfold base; omega
    have h₆ : k%512*65535+l.length*(511*65535) < base := by
      apply lt_of_le_of_lt _ (show 511*65535+127*(511*65535)<base by decide)
      rw [List.length_cons] at hl
      gcongr <;> omega
    rw [combine]
    constructor
    · simpa using (h₁.mul (Red.natural z (k%512)) h₂ h₅).add h₃ (h₂.times h₅) h₄ h₆
    · intro i
      have ht := (h₂.times h₅).plus h₄ h₆ i
      rw [List.length_cons, Nat.succ_mul,add_comm (l.length*_) (511*65535)]
      exact ht.trans (Nat.add_le_add (Nat.mul_le_mul_right 65535 (show k%512 ≤ 511 by omega)) le_rfl)

theorem unit_ok {p n i : ℕ} (h : unitTest n i p) (j : ℕ) :
    (atPos p j : F) = if j=i then 1 else 0 := by
  simp only [unitTest,Bool.and_eq_true,beq_iff_eq] at h
  let q := (p-base^i)/337
  have hq : Bounded q (2^23-1) := masked h.1
  have he : p = base^i+337*q := h.2
  have hm : 337*(2^23-1) < base := by decide
  rw [he,at_sum (bound_power i) (hq.times hm) (by decide),at_times hq hm,at_power,
    Nat.cast_add,Nat.cast_mul,show ((337:ℕ):F)=0 by decide,zero_mul,add_zero]
  split <;> simp

theorem full_ok {n : ℕ} {z : ℂ} {x : Fin n → ℂ} (hz : IsPrimitiveRoot z 84)
    {rows coeff : List ℕ} (h : ∀ p ∈ rows, Row z x p 0 ∧ Bounded p 65535)
    (hf : full n rows coeff) : x = 0 := by
  simp only [full,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hf
  apply Red.full hz
  intro i
  have hi : i.val < coeff.length := i.isLt.trans_le hf.1.2
  have he : (coeff[i.val],i.val) ∈ coeff.zipIdx := by
    exact List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  have hu := hf.2 _ he
  obtain ⟨r,hr,hx⟩ := (combine_ok h hf.1.1 coeff[i.val]).1
  refine ⟨r,fun j => ?_,hx⟩
  have hr' := hr j
  rw [unit_ok hu] at hr'
  simpa only [Fin.val_eq_val] using hr'

end Hepta.Q84


