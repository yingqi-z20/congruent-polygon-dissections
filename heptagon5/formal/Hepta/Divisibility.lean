module
public import Hepta.ThirdTurn

@[expose] public section
noncomputable section
namespace Hepta
open Complex Finset
open scoped ComplexConjugate

def Placement.mirrored (a : Placement) : Placement := ⟨!a.rev,a.u⁻¹,conj a.t⟩

theorem Placement.mirrored_at (a : Placement) (z) :
    a.mirrored.atPt z = conj (a.atPt z) := by
  cases hr : a.rev <;> simp [mirrored,atPt,hr,inv_eq_conj (Circle.norm_coe a.u)]

namespace Layout
open Gr

variable {L : Layout 7} {m k : ℕ} {g : Fin 5 → Placement}

theorem actual_partner (he : ∀ i z, (g i).atPt z = L.f i z) :
    ∃ i j : Fin 5, i ≠ j ∧
      (((g j).rev = (g i).rev ∧ (g j).u^7 = (g i).u^7) ∨
       ((g j).rev = !(g i).rev ∧ (g j).u^7 = (g i).u⁻¹^7)) := by
  rcases L.partner (by decide) with ⟨i,j,a,hij,ha,_,hf⟩|⟨i,j,a,hij,ha,hf⟩
  · have e (z) : (g j).atPt z = 0 + a * (g i).atPt z := by
      rw [he,he]
      simpa [rel] using hf (L.f i z)
    obtain ⟨hr,hu⟩ := Placement.relative e
    exact ⟨i,j,hij,.inl ⟨hr,by rw [hu,mul_pow,ha,one_mul]⟩⟩
  · have e (z) : (g j).atPt z = 0 + a * (g i).mirrored.atPt z := by
      rw [Placement.mirrored_at,he,he]
      simpa [rel] using hf (L.f i z)
    obtain ⟨hr,hu⟩ := Placement.relative e
    exact ⟨i,j,hij,.inr ⟨hr,by rw [hu,mul_pow,ha,one_mul]; rfl⟩⟩

theorem balanced_three (he : ∀ i z, (g i).atPt z = L.f i z)
    (hp : HasPeriod g m) (hm : 0 < m) (hs : balanced g (k*7)) : 3 ∣ m := by
  obtain ⟨i,j,hij,⟨hr,hu⟩|⟨hr,hu⟩⟩ := actual_partner he
  · exact twin_three hm hp hs hij.symm hr (by rw [mul_comm,pow_mul,pow_mul,hu])
  · have h : (g j).u^(k*7) = (g i).u⁻¹^(k*7) := by rw [mul_comm,pow_mul,pow_mul,hu]
    rw [inv_pow] at h
    apply cancelling hp hs hij
    unfold phase
    cases hi : (g i).rev <;> simp [hr,hi,inv_pow,h]

/-- Either a third turn or a fourth turn occurs in the rotation subgroup.
Independently it contains the seventh turns. -/
theorem Period.three_or_four (hp : L.Period m) : 3 ∣ m ∨ 4 ∣ m := by
  by_cases hm : m = 0
  · simp [hm]
  obtain ⟨g,hg,he⟩ := L.exact_form
  have h := (period_iff he).mp hp
  by_contra! hn
  obtain ⟨k,hk⟩ := balance_or hg (Nat.pos_of_ne_zero hm) h hn.1 hn.2
  exact hn.1 (balanced_three he h (Nat.pos_of_ne_zero hm) hk)

theorem Period.dichotomy (hp : L.Period m) : 21 ∣ m ∨ 28 ∣ m := by
  have h7 := hp.seven_dvd
  exact hp.three_or_four.imp
    (fun h => (show Nat.Coprime 3 7 by decide).mul_dvd_of_dvd_of_dvd h h7)
    (fun h => (show Nat.Coprime 4 7 by decide).mul_dvd_of_dvd_of_dvd h h7)

theorem turn_dichotomy (L : Layout 7) : 21 ∣ L.turnOrder ∨ 28 ∣ L.turnOrder :=
  L.period_order.dichotomy

theorem turn_dvd (hp : L.Period m) : L.turnOrder ∣ m := by
  have hu : L.Period (m % L.turnOrder) := by
    intro i j t a h
    have hh := hp i j t a h
    have he := L.period_order i j t a h
    rw [← Nat.mod_add_div m L.turnOrder,pow_add,pow_mul,he,one_pow,mul_one] at hh
    exact hh
  apply Nat.dvd_of_mod_eq_zero
  by_contra hn
  exact (Nat.mod_lt _ L.order_pos).not_ge (L.order_le (Nat.pos_of_ne_zero hn) hu)

end Layout
end Hepta
