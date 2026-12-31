module

public import Poly.AreaFactor

@[expose] public section

/-! Rational denominator removal for all regular polygons except the
triangle, square and hexagon. For an even order a separate factor of
two suffices. Oddness of the rotation order keeps this factor coprime
to its radical. -/

noncomputable section
namespace Poly.Area
open Hepta Denom

variable {R : RingC} {x u r : ℂ} {n m s a b : ℕ}

theorem even_chord {k : ℕ} (hk : 1 < k) (hu : u ∈ R) (hp : IsPrimitiveRoot u (2*k)) :
    Factor R ((u-1)^2) 2 := by
  have hneg : u^k = -1 := by
    have he := hp.pow_eq_one
    rw [pow_mul'] at he
    exact (sq_eq_one_iff.mp he).resolve_left
      (hp.pow_ne_one_of_pos_of_lt (by omega) (by omega))
  by_cases he : Even k
  · obtain ⟨j,hj⟩ := he
    rw [hj, ← two_mul, pow_mul'] at hneg
    apply ((Factor.geometric hu j).pow 2).trans
    refine ⟨u^j,R.pow_mem hu j,?_⟩
    linear_combination (2-u^j) * hneg
  · obtain ⟨j,hj⟩ := Nat.not_even_iff_odd.mp he
    have hu2 := hp.pow (by omega) (show 2*k=2*k from rfl)
    have hd := Factor.order (R.pow_mem hu 2) hu2 hk
    rw [pow_one] at hd
    obtain ⟨z,hz,hz'⟩ := (Factor.geometric hu 2).trans hd
    obtain ⟨w,hw,hw'⟩ := Factor.geometric hu k
    rw [hneg] at hw'
    rw [hj] at hz'
    push_cast at hz'
    have h1 : Factor R (u-1) 1 := by
      refine ⟨z+w*j,R.add_mem hz (R.mul_mem hw (R.natCast_mem j)),?_⟩
      linear_combination hz' + (j:ℂ) * hw'
    apply (h1.pow 2).trans
    exact ⟨2,by simp,by simp⟩

theorem cancel_with_root (ho : Odd s) (hs : root s ∈ R) (hb : 0 < b)
    (hm : 4 ≤ m) (hu : u ∈ R) (hp : IsPrimitiveRoot u m)
    (h : multiplier s * (u-1) * ((a:ℂ)/b) ∈ R) : (a:ℂ)/b ∈ R := by
  by_cases hme : Even m
  · obtain ⟨k,hk⟩ := hme
    rw [hk, ← two_mul] at hp
    apply cancel_even hb ho
    apply ((multiplier_sq ho hs).mul (even_chord (by omega) hu hp)).apply
    rw [← mul_pow, ← mul_pow]
    exact R.pow_mem h _
  · have hmo := Nat.not_even_iff_odd.mp hme
    have hm5 : 5 ≤ m := by have := Nat.odd_iff.mp hmo; omega
    obtain ⟨q,hq,hdiv,_,hlt⟩ := small_power hmo (dvd_refl m) (by omega)
    have hx : Factor R ((u-1)^(4*q)) ((N m:ℂ)^q) := by
      apply (Factor.order hu hp (hlt hm5)).trans
      obtain ⟨t,ht⟩ := hdiv
      exact ⟨t,R.natCast_mem _, by exact_mod_cast ht⟩
    apply cancel_odd (s := s) (m := m) hb hq
    apply (((multiplier_sq ho hs).pow (2*q)).mul hx).apply
    rw [← pow_mul, show 2*(2*q) = 4*q by omega, ← mul_pow, ← mul_pow]
    exact R.pow_mem h _

/-- The squared primitive root has order n or n/2. -/
theorem square_order (hn : 5 ≤ n) (hne : n ≠ 6) (hp : IsPrimitiveRoot r n) :
    ∃ m : ℕ, 4 ≤ m ∧ IsPrimitiveRoot (r^2) m := by
  by_cases he : Even n
  · obtain ⟨k,hk⟩ := he
    exact ⟨k,by omega,hp.pow (by omega) (by omega)⟩
  · exact ⟨n,by omega,hp.pow_of_coprime 2
      (Nat.coprime_two_left.mpr (Nat.not_even_iff_odd.mp he))⟩

theorem rational_mem (hn : 5 ≤ n) (hne : n ≠ 6) (hr : root n ∈ R) (ho : Odd s)
    (hs : root s ∈ R) (hb : 0 < b)
    (h : multiplier s * ((a:ℂ)/b * (root n - (root n)⁻¹)) ∈ R) :
    (a:ℂ)/b ∈ R := by
  obtain ⟨m,hm,hp⟩ := square_order hn hne (root_primitive (by omega))
  apply cancel_with_root ho hs hb hm (R.pow_mem hr 2) hp
  have hne' := (root_primitive (by omega : 0 < n)).ne_zero (by omega)
  convert R.mul_mem h hr using 1
  linear_combination multiplier s * ((a:ℂ)/b) * (inv_mul_cancel₀ hne')

end Poly.Area
