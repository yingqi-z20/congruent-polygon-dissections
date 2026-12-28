module
public import Hepta.BandShift

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

theorem near_not_half (ha : M.F.D.agrees j) (b : Bool) : ¬ M.h ∣ neighbor j b * 2 := by
  intro hd
  have ht : M.h ∣ neighbor j b * 6 := by
    rw [show neighbor j b * 6=neighbor j b * 2 * 3 by omega]
    exact dvd_mul_of_dvd_left hd 3
  have hs : M.h ∣ j*6 := M.F.six ha
  have hp := M.F.away M.high ha
  have h₆ : M.h ∣ 6 := by
    cases b
    · change M.h ∣ (j+1)*6 at ht
      rw [Nat.add_mul,one_mul,Nat.dvd_add_right hs] at ht
      exact ht
    change M.h ∣ (j-1)*6 at ht
    rw [show j*6=(j-1)*6+6 by omega,Nat.dvd_add_right ht] at hs
    exact hs
  exact (not_le.mpr M.high) (Nat.le_of_dvd (by decide) h₆)

theorem mod_three (ha : M.F.D.agrees j) (hr : ¬3 ∣ M.F.r) : ¬3 ∣ j := by
  have hh : 3 ∣ M.F.h := M.three
  have hl : M.F.r≤M.F.h := Nat.div_le_self _ _
  have he := M.F.agree_grid.mp ha
  have ht := Nat.mod_mod_of_dvd j hh
  omega

theorem on_third (hr : ¬3 ∣ M.F.r) : ∃ i, M.echo i ∧ 3 ∣ i ∧ ¬M.h ∣ i*2 := by
  obtain ⟨s,hs,ha⟩ := M.adjacent
  have hh := M.mod_three hs hr
  have hm (j : ℕ) (h : j%M.h=s%M.h) : j%3=s%3 := by
    rw [← Nat.mod_mod_of_dvd j M.three,h,Nat.mod_mod_of_dvd _ M.three]
  by_cases he : s%3=2
  · obtain ⟨j,hj,h,ht⟩ := ha false
    have := hm _ h
    exact ⟨_,ht,show 3 ∣ j+1 by omega,M.near_not_half hj false⟩
  obtain ⟨j,hj,h,ht⟩ := ha true
  have := hm _ h
  exact ⟨_,ht,show 3 ∣ j-1 by omega,M.near_not_half hj true⟩

/-- Two direct copies must not differ by a third of a turn. -/
theorem no_third : (M.a/M.b)^3≠1 := by
  intro h
  have hr : ¬3 ∣ M.F.r := by
    intro he
    have hh : (M.a/M.b)^(2*M.F.r)=1 :=
      orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr h).trans
        (dvd_mul_of_dvd_right he 2))
    rw [div_pow,div_eq_one] at hh
    exact M.first_two.2.2 hh
  obtain ⟨i,hi,hd,hn⟩ := M.on_third hr
  exact hn (M.pile_order h (orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_iff_pow_eq_one.mpr h).trans hd)) hi)

end Hepta.Mirror.Hub

