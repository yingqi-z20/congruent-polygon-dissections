module
public import Hepta.HighSlice

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

open Petal
open scoped Classical
variable {p : ℂ} (w : Germ M.L p) (g : Iso)

theorem prim_neighbor (hh : M.rev=false ∨ 12 ∣ M.h) (ha : M.F.D.agrees j)
    (b : Bool) (ht : ¬3∣neighbor j b) : Nat.Coprime (neighbor j b) M.h := by
  have hr := M.F.spacing ha
  have hj := M.F.away M.high ha
  have hc : Nat.Coprime (neighbor j b) j := by
    cases b
    · change Nat.Coprime (j+1) j
      simp
    change Nat.Coprime (j-1) j
    conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ j by omega)]
    simp
  have hd : Nat.Coprime (neighbor j b) 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr ht).symm
  rw [h,M.F.frequency_period,Nat.coprime_mul_iff_right]
  refine ⟨hc.of_dvd_right hr,?_⟩
  rcases M.F.choices with he|he
  · rw [he];exact hd
  have hr' : M.rev ≠ false := fun hx => by simp [Frame.d,M.uniform.mpr hx] at he
  have hp : 12 ∣ M.F.h := hh.resolve_left hr'
  have h₀ := M.F.frequency_period
  rw [he] at h₀
  have hs : 2∣M.F.r := by omega
  have hu := hs.trans hr
  have ht : ¬2 ∣ neighbor j b := by cases b <;> simp [neighbor] <;> omega
  rw [he]
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr ht).symm.mul_right hd

theorem prim_echo (hh : M.rev=false ∨ 12 ∣ M.h) :
    ∃ j, M.echo j ∧ Nat.Coprime j M.h := by
  obtain ⟨s,_,ha⟩ := M.adjacent
  have hm (j : ℕ) (h : j%M.h=s%M.h) : j%3=s%3 := by
    rw [← Nat.mod_mod_of_dvd j M.three,h,Nat.mod_mod_of_dvd _ M.three]
  by_cases he : s%3=2
  · obtain ⟨j,hj,h,ht⟩ := ha true
    have := hm _ h
    exact ⟨_,ht,M.prim_neighbor hh hj true (show ¬3∣j-1 by omega)⟩
  obtain ⟨j,hj,h,ht⟩ := ha false
  have := hm _ h
  exact ⟨_,ht,M.prim_neighbor hh hj false (show ¬3∣j+1 by omega)⟩

def Aperiodic := ∀ d : Circle, d^M.h=1 →
  (∀ x : Circle, x^M.h=1 → M.q w g (x*d) false = M.q w g x false) → d=1

theorem full_period (hh : M.rev=false ∨ 12 ∣ M.h) :
    ∃ (p : ℂ) (w : Germ M.L p) (g : Iso), M.Aperiodic w g := by
  obtain ⟨j,he,hj⟩ := M.prim_echo hh
  obtain ⟨p,w,g,hg⟩ := M.slice_echo he
  refine ⟨p,w,g,fun d hd hv => ?_⟩
  have h := Cycle.shift j (fun y : Cycle M.h => (M.q w g y.val false:ℂ)) ⟨d,hd⟩
  simp only [Subgroup.coe_mul,hv _ (Cycle.powers _)] at h
  have hw : d^j=1 := by
    apply Circle.ext
    rw [Circle.coe_pow,Circle.coe_one,← inv_eq_one]
    exact mul_right_cancel₀ hg (h.symm.trans (one_mul _).symm)
  exact orderOf_eq_one_iff.mp
    ((hj.of_dvd_left (orderOf_dvd_iff_pow_eq_one.mpr hw)).eq_one_of_dvd
      (orderOf_dvd_iff_pow_eq_one.mpr hd))

end Hepta.Mirror.Hub

