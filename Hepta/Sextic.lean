module
public import Hepta.StandardX42

@[expose] public section
noncomputable section
namespace Hepta.X42.Standard
variable {P : Frame 42} (s : Standard P)

def d := s.z ^ 7
def r := s.z ^ 36

theorem d6 : IsPrimitiveRoot (s.d.val:ℂ) 6 := by
  rw [d,Subgroup.coe_pow,Circle.coe_pow]
  exact s.prim.pow (by decide) (by decide)

theorem d_sq : IsPrimitiveRoot (((s.d^2).val):ℂ) 3 := by
  rw [Subgroup.coe_pow,Circle.coe_pow]
  exact s.d6.pow (by decide) (by decide)

theorem seven : IsPrimitiveRoot (s.r.val:ℂ) 7 := by
  rw [r,Subgroup.coe_pow,Circle.coe_pow]
  apply Q28.prim_seven
  · rw [← pow_mul,show 36*7 = 42*6 by decide,pow_mul,s.prim.pow_eq_one,one_pow]
  · intro e
    exact (by decide : ¬42 ∣ 36) (s.prim.dvd_of_pow_eq_one _ e)

theorem d_pow : s.d ^ 6 = 1 :=
  cycle_ext (by rw [Subgroup.coe_pow,Circle.coe_pow,s.d6.pow_eq_one,Subgroup.coe_one,Circle.coe_one])

theorem r_pow : s.r ^ 7 = 1 :=
  cycle_ext (by rw [Subgroup.coe_pow,Circle.coe_pow,s.seven.pow_eq_one,Subgroup.coe_one,Circle.coe_one])

theorem d_inv : s.d⁻¹ = s.d^5 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ',s.d_pow])

theorem d_cube_inv : (s.d^3)⁻¹ = s.d^3 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_add,show 3+3 = 6 by decide,s.d_pow])

theorem z42 : s.z^42 = 1 :=
  cycle_ext (by rw [Subgroup.coe_pow,Circle.coe_pow,s.prim.pow_eq_one,Subgroup.coe_one,Circle.coe_one])

theorem z_eq : s.z = s.d*s.r := by
  rw [d,r,← pow_add,show 7+36 = 42+1 by decide,pow_succ,s.z42,one_mul]

theorem z_pow : s.z^13 = s.d*s.r⁻¹ := by
  apply mul_right_cancel (b:=s.r)
  rw [inv_mul_cancel_right,d,r,← pow_add,show 13+36 = 42+7 by decide,pow_add,s.z42,one_mul]

theorem d_eq : (s.d.val:ℂ)^2 = s.d.val-1 := by
  have hm : (s.d.val:ℂ)^3 = -1 := by
    have h : ((s.d.val:ℂ)^3)^2 = 1^2 := by
      rw [← pow_mul,show 3*2=6 by decide,s.d6.pow_eq_one,one_pow]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left fun e =>
      (by decide : ¬6 ∣ 3) (s.d6.dvd_of_pow_eq_one _ e)
  have hn : (s.d.val:ℂ)+1 ≠ 0 := by
    intro e
    apply s.d_sq.ne_one (by decide)
    rw [Subgroup.coe_pow,Circle.coe_pow,eq_neg_of_add_eq_zero_left e]
    norm_num
  apply mul_left_cancel₀ hn
  linear_combination hm

theorem spin_sq (x) : P.spin s.d (P.spin s.d x) = P.spin s.d x - x := by
  rw [P.spin_spin,← sq]
  apply Subtype.ext
  rw [P.spin_val,Subgroup.coe_pow,Circle.coe_pow,s.d_eq,sub_mul,one_mul,← P.spin_val]
  rfl

theorem inv_spin (x) : P.spin s.d⁻¹ x = x - P.spin s.d x := by
  apply_fun P.spin s.d using (show Function.Injective (P.spin s.d) from by
    intro x y h
    simpa only [P.spin_spin,inv_mul_cancel,P.spin_one] using congrArg (P.spin s.d⁻¹) h)
  rw [P.spin_spin,mul_inv_cancel,P.spin_one,map_sub,s.spin_sq,sub_sub_cancel]

theorem decompose (x : Cycle 42) : ∃ j k : ℕ, s.d^j * s.r^k = x :=
  cycle_factors (p:=6) (q:=7) (a:=s.d) (b:=s.r) s.d6 s.seven (by decide) (by decide) x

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

def view (b : Bool) (j : ℕ) (z : E) : Deck 42 := (b,s.d^j * s.power z)

theorem view_onto (v : Deck 42) : ∃ b j z, s.view b j z = v := by
  obtain ⟨b,y⟩ := v
  obtain ⟨j,k,h⟩ := s.decompose y
  exact ⟨b,j,k,by rw [view,power_nat,h]⟩

theorem view_six (b j z) : s.view b (j+6) z = s.view b j z := by
  rw [view,view,pow_add,s.d_pow,mul_one]

end Hepta.X42.Standard
