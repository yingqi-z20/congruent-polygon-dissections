module
public import Hepta.HexReal

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hex
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hex) {j k : ℕ}


theorem mate (j) : (M.u:ℂ)^j*(conj (M.u:ℂ))^j=1 := by
  rw [← mul_pow,mul_conj',Circle.norm_coe]
  simp

theorem shifts (hj : j%6=3) (ho : Odd j) (hd : 7∣j) (ne : M.A≠M.B) :
    (M.A+M.B-M.C)*(M.u:ℂ)^j = (M.u:ℂ)^(2*j)*M.a+conj M.a := by
  rw [M.condition hj ho hd ne,two_mul,pow_add,add_mul,mul_right_comm _ (conj M.a),
    mul_comm (conj (M.u:ℂ)^j),M.mate,one_mul]
  ring

theorem force (ne : M.A≠M.B) : M.A+M.B=M.C ∧ conj M.a=M.a ∧ (M.m=84 ∨ M.a=0) := by
  let t := M.A+M.B-M.C
  let b := (M.u:ℂ)^21
  let z := (M.u:ℂ)^42
  have hb : b≠0 := pow_ne_zero _ (Circle.coe_ne_zero _)
  have hz : z≠0 := pow_ne_zero _ (Circle.coe_ne_zero _)
  have hn : z≠1 := M.hm
  have h₀ : t*b=z*M.a+conj M.a :=
    M.shifts (j:=21) (by decide) ⟨10,rfl⟩ (by decide) ne
  have h₁ : t*(b*z)=z^3*M.a+conj M.a := by
    unfold t b z
    rw [← pow_add,← pow_mul]
    exact M.shifts (j:=63) (by decide) ⟨31,rfl⟩ (by decide) ne
  have h₂ : t*(b*z^2)=z^5*M.a+conj M.a := by
    unfold t b z
    rw [← pow_mul,← pow_add,← pow_mul]
    exact M.shifts (j:=105) (by decide) ⟨52,rfl⟩ (by decide) ne
  have ht : t=0 := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hb hz) (pow_ne_zero 2 (sub_ne_zero.mpr hn)))
    linear_combination z^2*(h₁-h₀) - h₂ + h₁
  refine ⟨sub_eq_zero.mp ht,?_⟩
  by_cases he : z^2=1
  · have he' := (sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans (one_pow 2).symm)).resolve_left hn
    have hm : M.m∣84 := M.periodC.mpr ⟨by decide,by rw [show 84=42*2 by decide,pow_mul];exact he⟩
    exact ⟨by rw [ht,he'] at h₀;linear_combination -h₀,
      .inl (le_antisymm (Nat.le_of_dvd (by decide) hm) M.large)⟩
  have ha : M.a=0 := by
    apply mul_left_cancel₀ (mul_ne_zero hz (sub_ne_zero.mpr he))
    rw [ht] at h₀ h₁
    linear_combination h₀-h₁
  exact ⟨by simp [ha],.inr ha⟩

end Hepta.Mirror.Hex

