module
public import Hepta.OffAsym

@[expose] public section
noncomputable section
namespace Hepta.Offset
open Complex
open scoped ComplexConjugate

open Q42 Petal Arc
variable {ρ : ℂ} {L : Layout 7}

namespace Model
variable (F : Model L)

/-- The intersection of the three rotated copies of the heptagon fits in
the concentric unit disk, even when the rotation center is off center. -/
theorem radius {z : ℂ} (h : z ∈ F.room) : F.c^2 + ‖z‖^2 ≤ 1 := by
  have hv (j : ℕ) : F.c^2 + ‖z‖^2 + 2*(F.c*(F.ω^j*z).re) ≤ 1 := by
    have hu := pow_le_pow_left₀ (norm_nonneg _) (frame_disk (h j)) 2
    rw [Complex.sq_norm,normSq_add,← Complex.sq_norm,← Complex.sq_norm,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_mul,norm_pow,F.unit,one_pow,one_mul,
      mul_re,ofReal_re,ofReal_im,conj_re,zero_mul,sub_zero,one_pow] at hu
    exact hu
  have he := congrArg Complex.re (show F.ω^2*z+F.ω^1*z+F.ω^0*z=0 by
    rw [pow_one,pow_zero]
    linear_combination z*F.rel)
  rw [add_re,add_re,zero_re] at he
  linarith only [hv 0,hv 1,hv 2,congrArg (fun e : ℝ => F.c*e) he]

theorem center_room {y : ℂ} (h : F.free y) : -(F.e:ℂ) ∈ F.room := by
  obtain ⟨a,b⟩ := h 0 (by decide)
  have hh := F.room_convex a b (a:=1/2) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [F.d0,real_smul,real_smul] at hh
  convert hh using 1
  push_cast
  ring

theorem axes (h : -(F.e:ℂ) ∈ F.room) :
    |F.c| ≤ 1 ∧ |F.e| ≤ 1 ∧ |F.c-F.e|≤1 ∧ |F.c+F.e| ≤ 29/25 := by
  have h₀ := F.radius h
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h₀
  have h₁ := frame_disk (h 0)
  rw [pow_zero,one_mul,← sub_eq_add_neg,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h₁
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (frame_disk (h 1)) 2
  rw [pow_one,mul_neg,← sub_eq_add_neg,Complex.sq_norm,normSq_sub,← Complex.sq_norm,
    ← Complex.sq_norm,Complex.norm_real,Real.norm_eq_abs,sq_abs,norm_mul,F.unit,one_mul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_re,ofReal_im,zero_mul,sub_zero,conj_re,
    mul_re,ofReal_re,ofReal_re,ofReal_im,mul_zero,sub_zero] at h₂
  have he := congrArg Complex.re F.rel
  rw [← F.revω,add_re,add_re,conj_re,one_re,zero_re] at he
  rw [show F.ω.re= -1/2 by linarith only [he]] at h₂
  refine ⟨?_,?_,h₁,?_⟩
  · nlinarith [sq_abs F.c,sq_nonneg F.e]
  · nlinarith [sq_abs F.e,sq_nonneg F.c]
  · nlinarith [sq_abs (F.c+F.e),sq_nonneg (F.c-F.e)]

end Model
end Hepta.Offset

