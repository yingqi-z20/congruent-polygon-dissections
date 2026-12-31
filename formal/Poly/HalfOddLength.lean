module

public import Poly.HalfOddGeometry
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

/-! Independence over the integers of the width and the vertical
half-edge. Both twice-real and twice-imaginary parts of a root of unity
are algebraic integers. If both were rational and nonzero, their
squares could not add up to four. -/
noncomputable section
namespace Poly.HalfOdd
open Hepta Complex
open scoped ComplexConjugate

private theorem integral_rat {x : ℝ} (hx : IsIntegral ℤ (x:ℂ))
    (h : ∃ q : ℚ, (q:ℝ) = x) : ∃ i : ℤ, (i:ℝ) = x := by
  obtain ⟨q,rfl⟩ := h
  have hq : IsIntegral ℤ q := by
    apply (isIntegral_algebraMap_iff (B := ℂ)).mp
    simpa using hx
  obtain ⟨i,hi⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  exact ⟨i,by rw [← hi]; simp⟩

private theorem unit_not_rational {z : ℂ} (hz : IsIntegral ℤ z)
    (hc : IsIntegral ℤ (conj z)) (hu : ‖z‖ = 1) (hx : z.re < 0) (hy : 0 < z.im)
    (hr : ∃ q : ℚ, (q:ℝ) = z.re) (hi : ∃ q : ℚ, (q:ℝ) = z.im) : False := by
  have hI : IsIntegral ℤ I := IsIntegral.of_pow (by decide : 0 < 4)
    (by rw [show I ^ 4 = 1 by rw [show 4 = 2*2 by decide,pow_mul,I_sq]; norm_num]
        exact isIntegral_one)
  have hs : IsIntegral ℤ ((2*z.im:ℝ):ℂ) := by
    rw [show ((2*z.im:ℝ):ℂ) = (conj z-z)*I by apply Complex.ext <;> simp; ring]
    exact (hc.sub hz).mul hI
  have ht : IsIntegral ℤ ((2*z.re:ℝ):ℂ) := by rw [← add_conj]; exact hz.add hc
  obtain ⟨a,ha⟩ := hr
  obtain ⟨b,hb⟩ := hi
  obtain ⟨u,hu'⟩ := integral_rat ht ⟨2*a,by push_cast; rw [ha]⟩
  obtain ⟨v,hv'⟩ := integral_rat hs ⟨2*b,by push_cast; rw [hb]⟩
  have h : z.re*z.re + z.im*z.im = 1 := by rw [← normSq_apply,← Complex.sq_norm,hu,one_pow]
  have hu₀ : -2 < u ∧ u < 0 := by
    have : (-2:ℝ) < u ∧ (u:ℝ) < 0 := ⟨by nlinarith,by linarith⟩
    exact_mod_cast this
  have hv₀ : 0 < v ∧ v < 2 := by
    have : (0:ℝ) < v ∧ (v:ℝ) < 2 := ⟨by linarith,by nlinarith⟩
    exact_mod_cast this
  rw [show u = -1 by omega] at hu'
  rw [show v = 1 by omega] at hv'
  norm_num at hu' hv'
  nlinarith

variable {m : ℕ}

theorem width_not_rat (hm : 0 < m) (q : ℚ) : width m ≠ q * rise m := by
  intro h
  let z := vertex m m
  have hz : IsIntegral ℤ z :=
    IsIntegral.of_pow (by omega : 0 < 2*m+1)
      (by rw [show z^(2*m+1) = 1 from root_pow_n (by omega) _]; exact isIntegral_one)
  have hc : IsIntegral ℤ (conj z) :=
    IsIntegral.of_pow (by omega : 0 < 2*m+1)
      (by rw [← map_pow,show z^(2*m+1) = 1 from root_pow_n (by omega) _,map_one]
          exact isIntegral_one)
  have hy : 0 < z.im := rise_pos hm
  have hs : z.re*z.re + z.im*z.im = 1 := by
    rw [← normSq_apply,← Complex.sq_norm,show ‖z‖ = 1 from vertex_norm ..,one_pow]
  change 1 - z.re = (q:ℝ) * z.im at h
  have h' : z.re = 1 - (q:ℝ) * z.im := by linarith
  rw [h'] at hs
  have he : ((q:ℝ)^2 + 1) * z.im = 2*q := by
    apply mul_right_cancel₀ hy.ne'
    linarith
  let t := 2*q/(q^2+1)
  have ht : (t:ℝ) = z.im := by
    unfold t
    push_cast
    exact (div_eq_iff (by positivity)).mpr (by linarith)
  refine unit_not_rational hz hc (vertex_norm ..) (vertex_left hm) hy ⟨1-q*t,?_⟩ ⟨t,ht⟩
  push_cast
  rw [ht,h']

theorem lengths_independent (hm : 0 < m) (u v : ℤ)
    (h : (u:ℝ) * width m + (v:ℝ) * rise m = 0) : u = 0 ∧ v = 0 := by
  by_cases hu : u = 0
  · rw [hu,Int.cast_zero,zero_mul,zero_add] at h
    exact ⟨hu, Int.cast_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (rise_pos hm).ne')⟩
  exfalso
  apply width_not_rat hm (-(v:ℚ)/u)
  push_cast
  rw [div_mul_eq_mul_div,eq_div_iff (Int.cast_ne_zero.mpr hu)]
  linarith

end Poly.HalfOdd
