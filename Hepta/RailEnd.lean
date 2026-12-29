module
public import Hepta.RailEcho
public import Hepta.RailProof2
public import Hepta.RailProof3

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}

theorem bend_long (hr : M.rev=false) (hn : ¬ M.AP)
    (hd : j=2 ∨ j=3) : M.bend^j≠1 := by
  intro he
  have hh := M.nine
  have hh' := mt M.nine_AP hn
  have ht := orderOf_dvd_iff_pow_eq_one.mpr he
  have hp : Nat.Prime j := by rcases hd with rfl|rfl <;> decide
  rcases (Nat.dvd_prime hp).mp ht with h|h
  · exact hn (.inl (orderOf_eq_one_iff.mp h))
  rcases hd with rfl|rfl
  · have := Nat.le_of_dvd (by decide) (M.short_track Rail.t2 hr h (by decide) Rail.sound2)
    omega
  have := Nat.le_of_dvd (by decide) (M.short_track Rail.t3 hr h (by decide) Rail.sound3)
  omega

theorem next_not_ap (hr : M.rev=false) (hn : ¬M.AP) : ¬(M.next hr).AP := by
  intro h
  have ha : (M.next hr).a=M.b/M.a := M.next_a hr
  have hb : (M.next hr).b=M.a⁻¹ := M.next_b hr
  apply hn
  rcases h with h|⟨_,h|h⟩
  · right
    refine ⟨hr,.inl ?_⟩
    rw [ha,hb,← div_eq_mul_inv,div_eq_one] at h
    exact (pow_two _).trans (div_eq_iff_eq_mul.mp h).symm
  · right
    refine ⟨hr,.inr ?_⟩
    rw [ha,hb,div_pow,div_eq_iff_eq_mul,pow_two M.a,← mul_assoc,inv_mul_cancel,one_mul] at h
    exact h
  left
  rw [ha,hb,eq_comm,div_eq_iff_eq_mul,pow_two,mul_assoc,inv_mul_cancel,mul_one] at h
  rw [h,mul_inv_cancel]

theorem curve_long (hr : M.rev=false) (hn : ¬ M.AP)
    (hd : j=2 ∨ j=3) : (M.b/M.a^2)^j≠1 := by
  have ht := M.next_not_ap hr hn
  have hx := (M.next hr).bend_long (M.next_rev hr) ht hd
  rw [bend,M.next_a,M.next_b,← div_eq_mul_inv,div_div,← pow_two] at hx
  exact hx

end Hepta.Mirror.Hub

