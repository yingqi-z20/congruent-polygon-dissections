module

public import Poly.DenomArithmetic

@[expose] public section

/-! Cancellation over an arbitrary subring of the complex numbers.
If multiplying a high power of a rational by an integer of smaller
prime multiplicities puts it in the ring, the rational was already there. -/

noncomputable section
namespace Poly.Area

abbrev RingC := Subalgebra ℤ ℂ

variable {R : RingC} {j E a b : ℕ}

private theorem val_bound (j e x y : ℕ) (he : e < j) :
    min (e + j*x) (j*y) ≤ x + (j-1)*y := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [Nat.succ_sub_one]
  by_cases hxy : y ≤ x
  · apply min_le_of_right_le
    rw [Nat.succ_mul]
    omega
  · apply min_le_of_left_le
    have := Nat.mul_le_mul_left j (show x+1 ≤ y by omega)
    rw [Nat.mul_succ] at this
    rw [Nat.succ_mul]
    omega

theorem gcd_bound (ha : 0 < a) (hb : 0 < b) (hE : 0 < E)
    (hval : ∀ p, E.factorization p < j) :
    Nat.gcd (E*a^j) (b^j) ∣ a*b^(j-1) := by
  apply (Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_right (by positivity))
    (by positivity)).mp
  rw [Nat.factorization_gcd (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow]
  intro p
  simp only [Finsupp.inf_apply, add_apply, smul_apply, smul_eq_mul]
  exact val_bound _ _ _ _ (hval p)

/-- A Bézout identity after clearing the common denominator. -/
theorem cancel_rational (hb : 0 < b) (hE : 0 < E)
    (hval : ∀ p, E.factorization p < j)
    (h : (E:ℂ) * ((a:ℂ)/b)^j ∈ R) : (a:ℂ)/b ∈ R := by
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨t,ht⟩ := gcd_bound (Nat.pos_of_ne_zero ha) hb hE hval
  let u := Nat.gcdA (E*a^j) (b^j)
  let v := Nat.gcdB (E*a^j) (b^j)
  have he : (a:ℂ)*b^(j-1) = ((E:ℂ)*a^j*u + (b:ℂ)^j*v)*t := by
    have h1 := Nat.gcd_eq_gcd_ab (E*a^j) (b^j)
    have h2 : (a:ℤ)*b^(j-1) = (↑(Nat.gcd (E*a^j) (b^j)):ℤ)*t := by exact_mod_cast ht
    rw [h1] at h2
    dsimp only [u,v]
    exact_mod_cast h2
  have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hj : 1 ≤ j := by have := hval 2; omega
  have he' : (a:ℂ)/b = ((E:ℂ) * ((a:ℂ)/b)^j * u + v)*t := by
    rw [div_pow]
    apply mul_right_cancel₀ (pow_ne_zero j hb')
    calc
      _ = (a:ℂ)*b^(j-1) := by
        conv_lhs => rhs; rw [← Nat.sub_add_cancel hj, pow_succ]
        field_simp
      _ = _ := he
      _ = _ := by field_simp
  rw [he']
  exact R.mul_mem (R.add_mem (R.mul_mem h (R.intCast_mem _)) (R.intCast_mem _))
    (R.natCast_mem _)

open Denom

theorem cancel_odd {s m q : ℕ} (hb : 0 < b) (hq : 0 < q)
    (h : (N s:ℂ)^(2*q) * (N m:ℂ)^q * ((a:ℂ)/b)^(4*q) ∈ R) :
    (a:ℂ)/b ∈ R := by
  have hs := (N_squarefree s).ne_zero
  have hm := (N_squarefree m).ne_zero
  apply cancel_rational (j := 4*q) (E := N s^(2*q)*N m^q) hb (by positivity)
  · intro p
    have hs' := Nat.mul_le_mul_left (2*q)
      ((Nat.squarefree_iff_factorization_le_one hs).mp (N_squarefree s) p)
    have hm' := Nat.mul_le_mul_left q
      ((Nat.squarefree_iff_factorization_le_one hm).mp (N_squarefree m) p)
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_pow, Nat.factorization_pow]
    simp only [add_apply, smul_apply, smul_eq_mul]
    omega
  · push_cast
    exact h

theorem cancel_even {s : ℕ} (hb : 0 < b) (ho : Odd s)
    (h : (N s:ℂ)*2 * ((a:ℂ)/b)^2 ∈ R) : (a:ℂ)/b ∈ R := by
  have hc : (N s).Coprime 2 :=
    Nat.coprime_two_right.mpr (ho.of_dvd_nat (Nat.prod_primeFactors_dvd s))
  have hs := (Nat.squarefree_mul hc).mpr ⟨N_squarefree s,Nat.prime_two.squarefree⟩
  apply cancel_rational (j := 2) (E := N s * 2) hb (Nat.pos_of_ne_zero hs.ne_zero)
  · exact fun p => Nat.lt_succ_of_le ((Nat.squarefree_iff_factorization_le_one hs.ne_zero).mp hs p)
  · push_cast
    exact h

end Poly.Area
