module

public import Poly.DenomArithmetic
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Denominator control in the diameter argument of `pent6/面积整性.md`.

If `u` has order `m`, the product of the `m-1` factors `1-u^j` is `m`.
Thus `(u-1)^k` divides `m` in the integral ring for `k<m`. The small-power
estimate in `DenomArithmetic` converts this into a squarefree multiplier.
The final rational divisibility argument uses no field norms. -/

noncomputable section
namespace Poly.Denom

variable {n m p q k : ℕ} {r u z : ℂ}

/-- Transfer a short power of the multiplier through a root denominator. -/
theorem root_bound (hu : IsPrimitiveRoot u m) (hq : 0 < q)
    (hd : m ∣ N n ^ q) (hp : p*q < m)
    (hz : IsIntegral ℤ ((u-1)*z)) : IsIntegral ℤ ((N n : ℂ) * z^p) := by
  apply IsIntegral.of_pow hq
  obtain ⟨e,he⟩ := hd
  obtain ⟨w,hw,hw'⟩ := hu.self_sub_one_pow_dvd_order hp
  have hwI : IsIntegral ℤ w := (mem_integralClosure_iff ℤ ℂ).mp
    (adjoin_le_integralClosure (hu.isIntegral (by omega)) hw)
  rw [mul_pow, ← Nat.cast_pow, he, Nat.cast_mul, hw', ← pow_mul]
  convert (hwI.mul (isIntegral_natCast e)).mul (hz.pow (p*q)) using 1
  rw [mul_pow]
  ring

/-- All nontrivial `n`th roots are allowed, including imprimitive ones. -/
theorem root_good (ho : Odd n) (hu : u^n = 1) (he : u ≠ 1)
    (hz : IsIntegral ℤ ((1-u)*z)) : good n z := by
  have hd := orderOf_dvd_of_pow_eq_one hu
  have hm : 1 < orderOf u := by
    have := (ho.of_dvd_nat hd).pos
    have := mt orderOf_eq_one_iff.mp he
    omega
  obtain ⟨q,hq,hdiv,hlt,_⟩ := small_power ho hd hm
  apply root_bound (IsPrimitiveRoot.orderOf u) hq hdiv hlt
  simpa only [← neg_mul, neg_sub] using hz.neg

theorem root_diff_ne (hn : 5 ≤ n) (ho : Odd n) (hr : IsPrimitiveRoot r n) :
    r-r⁻¹ ≠ 0 := by
  have h2 := (hr.pow_of_coprime 2 (Nat.coprime_two_left.mpr ho)).ne_one (by omega)
  intro h
  apply h2
  rw [pow_two]
  exact (congrArg (· * r) (sub_eq_zero.mp h)).trans (inv_mul_cancel₀ (hr.ne_zero (by omega)))

/-- A primitive root of odd order at least five permits the fourth power. -/
theorem diff_fourth (hn : 5 ≤ n) (ho : Odd n) (hr : IsPrimitiveRoot r n) :
    IsIntegral ℤ ((N n : ℂ) * ((r-r⁻¹)⁻¹)^4) := by
  obtain ⟨q,hq,hdiv,_,hlt⟩ := small_power ho (dvd_refl n) (by omega)
  apply root_bound (hr.pow_of_coprime 2 (Nat.coprime_two_left.mpr ho)) hq hdiv (hlt hn)
  have he : (r^2-1)*(r-r⁻¹)⁻¹ = r := by
    rw [← div_eq_mul_inv, div_eq_iff (root_diff_ne hn ho hr),
      mul_sub, pow_two, mul_inv_cancel₀ (hr.ne_zero (by omega))]
  rw [he]
  exact hr.isIntegral ho.pos

/-- Removing the primitive chord denominator yields divisibility by the
numerator for any rational ratio in the good class. -/
theorem dvd_ratio {a : ℕ} (hn : 5 ≤ n) (ho : Odd n) (hr : IsPrimitiveRoot r n)
    (ha : 0 < a) (hk : 0 < k) (h : good n ((a : ℂ)/k * (r-r⁻¹))) : k ∣ a := by
  unfold good at h
  apply cancel_fourth ha hk (N_squarefree n)
  apply divides_of_integral (pow_pos hk 4)
  push_cast
  rw [mul_div_assoc, ← div_pow]
  convert (h.pow 2).mul (diff_fourth hn ho hr) using 1
  have hcan := mul_inv_cancel₀ (root_diff_ne hn ho hr)
  calc
    _ = (N n : ℂ)^3 * ((a:ℂ)/k)^4 * ((r-r⁻¹) * (r-r⁻¹)⁻¹)^4 := by rw [hcan]; ring
    _ = _ := by ring

theorem dvd (hn : 5 ≤ n) (ho : Odd n) (hr : IsPrimitiveRoot r n)
    (hk : 0 < k) (h : good n ((2*n : ℂ)/k * (r-r⁻¹))) : k ∣ 2*n :=
  dvd_ratio hn ho hr (by omega) hk (by push_cast; exact h)

end Poly.Denom
