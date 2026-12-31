module

public import Poly.DenomBasic
public import Mathlib.RingTheory.RootsOfUnity.Minpoly
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

/-! Short denominator estimates. Multiplicities of the prime factors of an
odd order are small enough to take a second or fourth power. -/

namespace Poly.Denom

/-- For an odd divisor `m > 1`, a small positive power of the squarefree
radical of `n` is a multiple of `m`. The stronger estimate fails at 3. -/
theorem small_power {n m : ℕ} (ho : Odd n) (hd : m ∣ n) (hm : 1 < m) :
    ∃ q : ℕ, 0 < q ∧ m ∣ N n ^ q ∧ 2*q < m ∧ (5 ≤ m → 4*q < m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hm.ne'
    have hpn := hpm.trans hd
    have hN : p ∣ N n := Finset.dvd_prod_of_mem (fun x => x)
      (Nat.mem_primeFactors.mpr ⟨hp,hpn,ho.pos.ne'⟩)
    have hp3 : 3 ≤ p := by
      have := Nat.odd_iff.mp (ho.of_dvd_nat hpn)
      have := hp.two_le
      omega
    obtain ⟨t,rfl⟩ := hpm
    by_cases ht : t = 1
    · subst t
      rw [mul_one]
      exact ⟨1, by decide, by simpa using hN, by omega, by omega⟩
    have htd : t ∣ n := (Nat.dvd_mul_left t p).trans hd
    have ht3 : 3 ≤ t := by
      have := Nat.odd_iff.mp (ho.of_dvd_nat htd)
      omega
    have hpt := Nat.mul_le_mul_right t hp3
    obtain ⟨q,hq,dq,h2,_⟩ := ih t (by omega) htd (by omega)
    refine ⟨q+1, by omega, ?_, by omega, by omega⟩
    rw [pow_succ']
    exact mul_dvd_mul hN dq

/-- A rational algebraic integer has trivial reduced denominator. -/
theorem divides_of_integral {a b : ℕ} (hb : 0 < b)
    (h : IsIntegral ℤ ((a : ℂ) / b)) : b ∣ a := by
  have hi : IsIntegral ℤ ((a : ℚ) / b) := by
    apply IsIntegral.tower_bot (FaithfulSMul.algebraMap_injective ℚ ℂ)
    simpa using h
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hz' : (z : ℚ) = (a : ℚ) / b := by simpa using hz
  have he : (a : ℚ) = (b : ℚ) * z := by
    rw [mul_comm]
    exact ((eq_div_iff (by exact_mod_cast hb.ne')).mp hz').symm
  apply Int.natCast_dvd_natCast.mp
  exact ⟨z, by exact_mod_cast he⟩

/-- A cube of a squarefree multiplier cannot cancel the fourth power of
a nontrivial reduced denominator. -/
theorem cancel_fourth {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : Squarefree d)
    (h : b^4 ∣ d^3 * a^4) : b ∣ a := by
  have hn := hd.ne_zero
  have h₁ := (Nat.factorization_le_iff_dvd (by positivity)
    (mul_ne_zero (pow_ne_zero 3 hn) (pow_ne_zero 4 ha.ne'))).mpr h
  rw [Nat.factorization_mul (pow_ne_zero 3 hn) (pow_ne_zero 4 ha.ne'),
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow] at h₁
  apply (Nat.factorization_le_iff_dvd hb.ne' ha.ne').mp
  intro p
  have hd₁ := (Nat.squarefree_iff_factorization_le_one hn).mp hd p
  specialize h₁ p
  simp only [add_apply, smul_apply, smul_eq_mul] at h₁
  omega

end Poly.Denom
