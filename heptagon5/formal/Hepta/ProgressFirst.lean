module
public import Hepta.ProgressChoice

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

theorem monic {x y : Circle} (he : (x:ℂ)+y=1) :
    x*y=1 ∧ (x:ℂ)^3= -1 := by
  have hf := congrArg (starRingEnd ℂ) he
  rw [map_add,map_one,← inv_eq_conj (Circle.norm_coe _),
    ← inv_eq_conj (Circle.norm_coe _)] at hf
  have hx := Circle.coe_ne_zero x
  have hy := Circle.coe_ne_zero y
  field_simp at hf
  have ht : (x:ℂ)*y=1 := by linear_combination he-hf
  refine ⟨Circle.ext (by rw [Circle.coe_mul,Circle.coe_one,ht]),?_⟩
  linear_combination ((x:ℂ)+1)*x*he - ((x:ℂ)+1)*ht

theorem nine_AP (hh : M.h=9) : M.AP := by
  have hd : M.rev=false := Bool.eq_false_iff.mpr fun hr => by have := M.six hr;omega
  have hr : M.F.r=3 := by rw [Frame.r,Frame.d,ite_eq_left (M.uniform.mpr hd),← h,hh]
  have he := M.coincide.mp M.F.basic
  simp [center,hd,hr] at he
  have ha : (M.a:ℂ)^9=1 := by rw [← Circle.coe_pow,← hh,M.roots.1,Circle.coe_one]
  have hb : (M.b:ℂ)^9=1 := by rw [← Circle.coe_pow,← hh,M.roots.2.1,Circle.coe_one]
  have hp : (M.a:ℂ)^3*(M.b:ℂ)^3=1 := by
    have h₀ : ((M.a:ℂ)^3+M.b^3)*((M.a:ℂ)^6-M.a^3*M.b^3+M.b^6)=1+1 := by
      linear_combination ha+hb
    linear_combination (-(M.a:ℂ)^6 + M.a^3*M.b^3 - M.b^6 + (M.a:ℂ)^3 + M.b^3 - 1) / 3*he
      + h₀/3
  have h₁ : ((M.a:ℂ)*M.b - 1)*((M.a:ℂ)*M.b-(M.a:ℂ)^3)*((M.a:ℂ)*M.b-(M.b:ℂ)^3)=0 := by
    linear_combination -((M.a:ℂ)*M.b - 1)*M.a*M.b*he + (M.a:ℂ)*M.b*hp
  rcases mul_eq_zero.mp h₁ with hh|hh
  · rcases mul_eq_zero.mp hh with ht|ht
    · exact .inl (Circle.ext (by rw [Circle.coe_mul,Circle.coe_one]; exact sub_eq_zero.mp ht))
    refine .inr ⟨hd,.inl (Circle.ext ?_)⟩
    rw [Circle.coe_pow]
    apply mul_left_cancel₀ (Circle.coe_ne_zero M.a)
    linear_combination -ht
  refine .inr ⟨hd,.inr (Circle.ext ?_)⟩
  rw [Circle.coe_pow]
  apply mul_left_cancel₀ (Circle.coe_ne_zero M.b)
  linear_combination -hh

theorem twelve_AP (hr : M.rev=true) (hh : M.h=12) : M.a*M.b=1 := by
  have hu : ¬M.F.unified := by rw [M.uniform,hr];decide
  have h₀ : M.F.r=2 := by rw [Frame.r,Frame.d,ite_eq_right hu,← h,hh]
  have he := M.coincide.mp M.F.basic
  simp [center,hr,h₀] at he
  obtain ⟨ht,hx⟩ := monic (x:=M.a^2) (y:=M.b^2) (by rw [Circle.coe_pow,Circle.coe_pow];exact he)
  have hv := congrArg (fun d : Circle => (d:ℂ)) ht
  simp only [Circle.coe_mul,Circle.coe_pow,Circle.coe_one] at hv hx
  have hn : ((M.a:ℂ)*M.b)^2 = 1^2 := by rw [mul_pow,hv,one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hn with he|he
  · exact Circle.ext (by rw [Circle.coe_mul,Circle.coe_one,he])
  apply (M.no_third _).elim
  rw [div_pow,div_eq_one]
  apply Circle.ext
  rw [Circle.coe_pow,Circle.coe_pow]
  apply mul_left_cancel₀ (pow_ne_zero 3 (Circle.coe_ne_zero M.a))
  have h₁ := congrArg (fun z : ℂ => z^3) he
  linear_combination hx - h₁

end Hepta.Mirror.Hub

