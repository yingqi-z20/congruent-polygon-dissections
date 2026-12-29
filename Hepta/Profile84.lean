module
public import Hepta.OffsetKernel
public import Hepta.Mac337

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Num

theorem causes84 (hm : F.m=84) (hh : 6<F.h) :
    (F.h=21 ∨ F.h=42) ∧ (F.Out 2 42 ∨ F.Out 4 21) := by
  have hq : F.q ≤ 7 := by
    have := F.three_h
    have := F.hm
    have hw := F.mul
    have h₂ := F.q_min
    rw [hm] at this hw
    by_contra! h
    have h₁ : F.h * 8 ≤ 84 := by rw [hw];exact Nat.mul_le_mul_left _ h
    have h₃ := F.three_h
    have h₄ : F.h=9 := by omega
    rw [h₄] at this
    omega
  have hd : ∃ j, F.D.Sing j ∧ ¬F.D.agrees j := by
    by_contra! h
    have ht := F.D.upper_simple F.grid (fun i hi => (F.grid_iff _).mpr (h _ hi)) F.simple
    have := F.floor
    have := F.grid_size
    omega
  obtain ⟨j,hs,ha⟩ := hd
  have h₁ : 21 ∣ F.h := (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd F.three_h
    (F.rare_seven hs ha)
  have h₂ : F.h ≤ 42 := by
    have h₃ := (Nat.mul_le_mul_left F.h F.q_min).trans_eq F.mul.symm
    omega
  have he : F.h=21 ∨ F.h=42 := by omega
  refine ⟨he,?_⟩
  rcases F.rare hs ha with e|e|e
  · exact .inr ((show F.has 21 from ⟨j,hs,ha,e⟩).canon hm)
  · have ht := (show F.has 28 from ⟨j,hs,ha,e⟩).canon (k:=3) hm
    exact (F.guarded ht.singular (by rcases he with e|e <;> rw [e]; decide)).elim
  exact .inl ((show F.has 42 from ⟨j,hs,ha,e⟩).canon hm)

theorem odd84 (hm : F.m=84) (hh : 6<F.h) (i) : F.u i^42 ≠ 1 := by
  intro h
  have he := (F.causes84 hm hh).1
  have ha : 42 < F.m := by omega
  have he' := F.flat.mp (show F.h ∣ 42 by rcases he with e|e <;> rw [e]; decide)
  apply Nat.not_dvd_of_pos_of_lt (by decide : 0<42) ha
  exact F.period_iff.mpr fun k => by rw [← he' k,he' i,h]

theorem angle84 (hm : F.m=84) (hh : 6<F.h) (i) :
    ∃ a : Fin 42, (F.u i:ℂ) = root 84 ^ (2*a.val+1) := by
  have h : (F.u i:ℂ)^84=1 := by rw [← Circle.coe_pow,← hm,F.u_pow,Circle.coe_one]
  obtain ⟨k,hk,he⟩ := (root_primitive (by decide : 0<84)).eq_pow_of_pow_eq_one h
  have hx : ¬2∣k := by
    rintro ⟨l,rfl⟩
    apply F.odd84 hm hh i
    apply Circle.ext
    rw [Circle.coe_pow,← he,← pow_mul,show 2*l*42=84*l by omega,pow_mul,
      (root_primitive (by decide : 0<84)).pow_eq_one,one_pow,Circle.coe_one]
  refine ⟨⟨k/2,by omega⟩,?_⟩
  dsimp
  rw [show 2*(k/2)+1=k by omega,he]

end Hepta.Mirror.Frame

