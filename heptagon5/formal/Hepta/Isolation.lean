module
public import Hepta.BeamLift

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Pencil

variable {s : ℕ} {u w y : ℕ → Duo}

theorem agree_singular (ha : F.D.agrees j) : F.D.Sing j := by
  apply F.singular.mpr
  rw [F.eq_parts.mp ha]
  rfl

theorem step_three (ha : F.D.agrees j) (hb : F.D.agrees (j+k)) : F.h ∣ k*3 := by
  apply F.flat.mpr
  intro i
  have hw (l u) : F.v (j+l) u ^ 3 = F.v j u ^ 3 * F.u u ^ (l*3) := by
    rw [F.cube_phase,F.cube_phase,Nat.add_mul,pow_add]
    split <;> simp
  have e := F.common_cube hb i
  rw [hw,hw,F.common_cube ha i] at e
  exact mul_left_cancel e

theorem gap (hh : 6 < F.h) (ha : F.D.agrees j) (hk : 0<k) (hl : k≤2) :
    ¬ F.D.agrees (j+k) := fun hb => by
  have := Nat.le_of_dvd (show 0<k*3 by omega) (F.step_three ha hb)
  omega

theorem away (hh : 6 < F.h) (ha : F.D.agrees j) : 2 ≤ j := by
  have hp := F.D.sing_pos F.mpos (F.agree_singular ha)
  have := Nat.le_of_dvd (show 0<j*6 by omega) (F.six ha)
  omega

def focused (u : ℕ → Duo) : Prop := ∀ i, ¬ F.D.agrees i → u i = 0

theorem isolated (hh : 6 < F.h) (hs : F.D.agrees s) (hk : F.h ∣ k)
    (hv : F.D.Strand u w y) (hc : F.focused u) (hu : u (s+k) false ≠ 0) :
    ∃ v, v ≠ 0 ∧ F.pencil s 1 (conj (F.point k)) v = 0 := by
  have he := F.agree_at hs hk
  have hl := F.away hh hs
  refine ⟨_,F.packet_ne hu w,(F.law_iff ..).mpr (F.beam_law hl hk he hv (hc _ ?_) (hc _ ?_))⟩
  · intro ha
    apply F.gap hh ha (k:=2) (by decide) (by decide)
    rwa [show s-2+k+2=s+k by omega]
  rw [show s+2+k=s+k+2 by omega]
  exact F.gap hh he (by decide) (by decide)

end Hepta.Mirror.Frame

