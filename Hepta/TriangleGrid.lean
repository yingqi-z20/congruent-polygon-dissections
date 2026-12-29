module
public import Hepta.Spacing

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

theorem agree_add (hd : F.h ∣ k) : F.D.agrees (j+k) ↔ F.D.agrees j := by
  refine ⟨?_,fun h => F.agree_at h hd⟩
  have he (b) : F.component (j+k) b = (F.u 0:ℂ)^k * F.component j b := by
    rw [component,component,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split
    · rw [pow_add,← Circle.coe_pow (F.u i) k,← F.flat.mp hd i,Circle.coe_pow,mul_comm]
    simp
  rw [F.eq_parts,F.eq_parts,he,he]
  exact mul_left_cancel₀ (pow_ne_zero _ (Circle.coe_ne_zero _))

theorem reduce : F.D.agrees j ↔ F.D.agrees (j%F.h) := by
  have he := F.agree_add (j:=j%F.h) (dvd_mul_right F.h (j/F.h))
  rwa [Nat.mod_add_div] at he

theorem opposite (hd : F.h ∣ j+k) (ha : F.D.agrees j) : F.D.agrees k := by
  have he (b) : F.component k b = (F.u 0:ℂ)^(j+k) * conj (F.component j b) := by
    rw [component,component,map_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    split
    · rw [← Circle.coe_pow (F.u 0),F.flat.mp hd i,Circle.coe_pow,pow_add,
        ← inv_eq_conj (by rw [norm_pow,Circle.norm_coe,one_pow]),mul_comm ((F.u i:ℂ)^j),
        mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (Circle.coe_ne_zero _)),mul_one]
    simp
  rw [F.eq_parts,he,he,F.eq_parts.mp ha]

theorem agree_grid : F.D.agrees j ↔ j%F.h=F.r ∨ j%F.h=F.h-F.r := by
  have e {k} (ha : F.D.agrees k) := IndexBound.two_residues F.hpos F.choices
    F.frequency_period (F.char_order ha)
  refine ⟨e,fun hj => ?_⟩
  obtain ⟨s,hs⟩ := F.force_triangle
  have hd : F.h ∣ F.r+(F.h-F.r) := by
    have hh : F.r ≤ F.h := Nat.div_le_self _ _
    rw [Nat.add_sub_of_le hh]
  have hd' : F.h ∣ F.h-F.r+F.r := by rwa [add_comm]
  apply F.reduce.mpr
  have ht := F.reduce.mp hs
  rcases e hs with h|h <;> rw [h] at ht <;> rcases hj with h'|h' <;> rw [h']
  · exact ht
  · exact F.opposite hd ht
  · exact F.opposite hd' ht
  exact ht

theorem spacing (ha : F.D.agrees j) : F.r ∣ j :=
  (Nat.mul_dvd_mul_iff_right F.dpos).mp (by
    rw [← F.frequency_period,← at_dvd F.hpos,F.char_order ha])

theorem basic : F.D.agrees F.r := by
  have h : F.r < F.h := by
    have := F.rpos
    have he := F.frequency_period
    rcases F.choices with e|e <;> rw [e] at he <;> omega
  exact F.agree_grid.mpr (.inl (Nat.mod_eq_of_lt h))

end Hepta.Mirror.Frame

