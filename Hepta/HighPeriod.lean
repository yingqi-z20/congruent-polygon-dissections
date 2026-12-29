module
public import Hepta.HighFit

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (M : Hub) {j k : ℕ}


theorem rel : M.h ∣ j ↔ M.a^j=1 ∧ M.b^j=1 := by
  rw [h,M.F.flat,a,b,div_pow,div_pow,div_eq_one,div_eq_one]
  constructor
  · exact fun he => ⟨(he _).symm.trans (he _),(he _).symm.trans (he _)⟩
  rintro ⟨hx,hy⟩
  have hh (i) : M.F.u i^j=M.F.u M.z^j := by
    rcases M.cover i with rfl|rfl|rfl
    · exact hx
    · exact hy
    · rfl
  exact fun i => (hh _).trans (hh _).symm

theorem period : M.F.m ∣ j ↔ M.h ∣ j ∧ M.u^j=1 := by
  rw [M.F.period_iff,u,inv_pow,inv_eq_one]
  constructor
  · intro hw
    exact ⟨M.F.flat.mpr (fun i => (hw 0).trans (hw i).symm),hw M.z⟩
  rintro ⟨hd,hz⟩ i
  have ht := M.F.flat.mp hd
  exact (ht i).symm.trans ((ht _).trans hz)

theorem remote (hh : 9<M.h) : M.u^(14*M.h)≠1 := by
  intro he
  have hm := M.period.mpr ⟨dvd_mul_left ..,he⟩
  rw [mul_comm,M.F.mul] at hm
  exact M.F.nonresonance hh ((Nat.mul_dvd_mul_iff_left M.F.hpos).mp hm)

theorem three : 3 ∣ M.h := M.F.three_h
theorem nine : 9 ≤ M.h := by have := M.three;have : 6<M.h := M.high;omega
theorem six (hr : M.rev=true) : 6 ∣ M.h := by
  have ht : ¬M.F.unified := by rw [M.uniform,hr];decide
  simpa [Frame.d,ht,h] using M.F.dh

def pos : Fin 3 → Fin 3 := ![M.x,M.y,M.z]

theorem sum :
    (M.F.v M.F.r M.x:ℂ) + M.F.v M.F.r M.y + M.F.v M.F.r M.z = 0 := by
  have he : Function.Surjective M.pos := by
    intro i
    rcases M.cover i with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  let e := Equiv.ofBijective M.pos (Finite.surjective_iff_bijective.mp he)
  have hp := Equiv.sum_comp e (fun i => (M.F.v M.F.r i:ℂ))
  rw [Fin.sum_univ_three,Fin.sum_univ_three] at hp
  exact hp.trans (M.F.triangle.mp M.F.basic)

theorem first_two : M.a^(2*M.F.r)≠1 ∧ M.b^(2*M.F.r)≠1 ∧
    M.a^(2*M.F.r)≠M.b^(2*M.F.r) := by
  let v := M.F.v M.F.r
  have he i : v i^2=M.F.u i^(2*M.F.r) := by rw [mul_comm];exact M.F.square_phase _ _
  have hw : ¬3∣2 := by decide
  simp only [a,b,div_pow,← he]
  exact ⟨fun h => hw (triangle_three (z:=v M.y) (by rw [add_right_comm];exact M.sum) (div_eq_one.mp h)),
    fun h => hw (triangle_three (z:=v M.x) (by rw [add_comm,←add_assoc];exact M.sum) (div_eq_one.mp h)),
    fun h => hw (triangle_three M.sum (mul_right_cancel (by simpa only [div_eq_mul_inv] using h)))⟩

end Hepta.Mirror.Hub

