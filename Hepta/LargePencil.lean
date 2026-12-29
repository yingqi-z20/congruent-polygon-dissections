module
public import Hepta.TotientRange

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Pencil

variable {s : ℕ} {u w y : ℕ → Duo}

theorem three_h : 3 ∣ F.h := (show 3 ∣ F.d by rcases F.choices with e|e <;> rw [e];decide).trans F.dh

theorem guarded (hs : F.D.Sing j) : ¬F.h ∣ j*14 := by
  by_cases ht : F.D.Sing (7*j)
  · have h := F.apart (F.agrees_seven ht (dvd_mul_right ..))
    rwa [show 7*j*2=j*14 by omega] at h
  exact F.no_flat_peak hs ht

theorem low_plain (he : F.m=63 ∨ F.m=126) : F.exceptions.card=0 := by
  by_contra hn
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨hs,ha⟩ := F.exceptional.mp hi
  have hd : 21 ∣ F.h := (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd F.three_h
    (F.rare_seven hs ha)
  have hp : F.m.totient=36 := by rcases he with h|h <;> rw [h] <;> decide
  have hq : 6 ≤ F.q := by have := F.arithmetic;omega
  have h' : F.h=21 := by
    have hm := (Nat.mul_le_mul_left F.h hq).trans_eq F.mul.symm
    have := F.hpos
    omega
  have hw := (at_dvd F.mpos).mp (F.order84 hs ha)
  have h9 : 9 ∣ i.val*84 := (show 9 ∣ F.m by omega).trans hw
  have ht : 3 ∣ i.val := by
    have hh : 3 ∣ i.val*28 := (Nat.mul_dvd_mul_iff_right (by decide : 0<3)).mp
      (by rw [Nat.mul_assoc];exact h9)
    exact (by decide : Nat.Coprime 3 28).dvd_of_dvd_mul_right hh
  exact F.guarded hs (by rw [h'];exact (Nat.mul_dvd_mul ht (by decide : 7 ∣ 14)))

theorem budget (hm : F.m≠84) : F.exceptions.card+12 < 4*groups F.m := by
  have e := groups_eq F.L.seven_dvd_order
  change F.m.totient = 6 * groups F.m at e
  by_cases ht : F.m.totient ≤ 36
  · have hh : F.m=63 ∨ F.m=126 := by
      rcases IndexBound.up_to_36 F.mpos ht F.dvd21 F.large with h|h|h <;> omega
    have hp : F.m.totient=36 := by rcases hh with h|h <;> rw [h] <;> decide
    rw [F.low_plain hh]
    omega
  have := F.exceptions_size
  omega

theorem large_pencil (hh : 6 < F.h) (hm : F.m≠84) :
    ∃ s, F.D.agrees s ∧ F.Full s := F.full hh (F.budget hm)

end Hepta.Mirror.Frame

