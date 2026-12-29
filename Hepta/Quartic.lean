module
public import Hepta.Standard28

@[expose] public section
noncomputable section
namespace Hepta

theorem cycle_factors {p q : ℕ} {a b : Cycle (p*q)}
    (ha : IsPrimitiveRoot (a.val:ℂ) p) (hb : IsPrimitiveRoot (b.val:ℂ) q)
    (hc : p.Coprime q) (hm : 0 < p*q) (x : Cycle (p*q)) :
    ∃ j k : ℕ, a^j * b^k = x := by
  let : NeZero (p*q) := ⟨hm.ne'⟩
  have hd : IsPrimitiveRoot ((a.val:ℂ)*b.val) (p*q) := by
    have ht := (Commute.all (a.val:ℂ) (b.val:ℂ)).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [← ha.eq_orderOf,← hb.eq_orderOf]; exact hc)
    rw [← ha.eq_orderOf,← hb.eq_orderOf] at ht
    exact (congrArg (IsPrimitiveRoot ((a.val:ℂ)*b.val)) ht).mp (IsPrimitiveRoot.orderOf _)
  have hx : (x.val:ℂ)^(p*q) = 1 := by rw [← Circle.coe_pow,Cycle.powers,Circle.coe_one]
  obtain ⟨j,_,he⟩ := hd.eq_pow_of_pow_eq_one hx
  exact ⟨j,j,cycle_ext (by simpa [mul_pow] using he)⟩

namespace Q28.Standard
open Function
variable {P : Frame 28} (s : Standard P)

theorem d4 : IsPrimitiveRoot (s.d.val:ℂ) 4 := by
  apply (IsPrimitiveRoot.iff_def ..).mpr
  refine ⟨?_,fun _ he => Num.four_dvd s.quarter he⟩
  rw [show 4=2*2 from rfl,pow_mul,s.quarter]
  norm_num

theorem quarter_sq : IsPrimitiveRoot (((s.d^2).val):ℂ) 2 := by
  rw [Subgroup.coe_pow,Circle.coe_pow]
  exact s.d4.pow (by decide) (by decide)

theorem d_pow : s.d ^ 4 = 1 :=
  cycle_ext (by rw [Subgroup.coe_pow,Circle.coe_pow,s.d4.pow_eq_one,Subgroup.coe_one,Circle.coe_one])

theorem r_pow : s.r ^ 7 = 1 :=
  cycle_ext (by rw [Subgroup.coe_pow,Circle.coe_pow,s.seven.pow_eq_one,Subgroup.coe_one,Circle.coe_one])

theorem spin_sq (x) : P.spin s.d (P.spin s.d x) = -x := by
  rw [P.spin_spin,← sq]
  apply Subtype.ext
  rw [P.spin_val,Subgroup.coe_pow,Circle.coe_pow,s.quarter,neg_one_mul]
  rfl

theorem inv_spin (x) : P.spin s.d⁻¹ x = -(P.spin s.d x) := by
  have h := s.spin_sq (P.spin s.d⁻¹ x)
  rw [P.spin_spin s.d s.d⁻¹,mul_inv_cancel,P.spin_one] at h
  exact neg_injective (by rw [neg_neg,h])

theorem decompose (x : Cycle 28) : ∃ j k : ℕ, s.d^j * s.r^k = x :=
  cycle_factors (p:=4) (q:=7) (a:=s.d) (b:=s.r) s.d4 s.seven (by decide) (by decide) x

def power (z : E) := s.r^z.val

theorem power_nat (n : ℕ) : s.power n = s.r ^ n := by
  rw [power,ZMod.val_natCast]
  nth_rw 2 [← Nat.mod_add_div n 7]
  rw [pow_add,pow_mul,s.r_pow,one_pow,mul_one]

theorem power_add (x y : E) : s.power (x+y) = s.power x * s.power y := by
  have h : ((x.val+y.val : ℕ) : E) = x+y := by simp
  rw [← h,s.power_nat,pow_add]
  rfl

theorem power_sub (x y : E) : s.power (x-y) = s.power x * (s.power y)⁻¹ := by
  apply mul_right_cancel (b := s.power y)
  rw [← s.power_add,sub_add_cancel,inv_mul_cancel_right]

def view (b : Bool) (j : ℕ) (z : E) : Deck 28 := (b,s.d^j * s.power z)

theorem view_onto (v : Deck 28) : ∃ b j z, s.view b j z = v := by
  obtain ⟨b,y⟩ := v
  obtain ⟨j,k,h⟩ := s.decompose y
  exact ⟨b,j,k,by rw [view,power_nat,h]⟩

theorem view_four (b z) : s.view b 4 z = s.view b 0 z := by rw [view,view,d_pow,pow_zero]

end Q28.Standard
end Hepta

