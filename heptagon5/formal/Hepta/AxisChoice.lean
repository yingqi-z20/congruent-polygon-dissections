module
public import Hepta.CenterOffset

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Pencil

variable {F} {s : ℕ} {A C z : ℂ} {v : State}

theorem zero_mode (ha : F.D.agrees s) : F.component s false = 0 ↔ F.unified := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨p⟩ := F.side hn
    have hw : F.component s (!p.b) = 0 := (level ha _).trans h
    rw [p.single] at hw
    exact pow_ne_zero _ (Circle.coe_ne_zero _) hw
  intro hu
  rcases F.common_iff.mp hu with h|h
  · exact F.component_null h s
  exact (F.eq_parts.mp ha).trans (F.component_null h s)

theorem axial (hh : 6<F.h) (hm : F.m≠84) (hc : F.Common C A) :
    C=conj C ∨ (F.unified ∧ A=conj A) ∨ (¬F.unified ∧ A+conj C=0) := by
  by_cases hn : C=conj C
  · exact .inl hn
  right
  obtain ⟨s,ha,hf⟩ := F.large_pencil hh hm
  obtain ⟨dm,dn⟩ := F.slopes hh ha
  rw [← F.field_slope] at dm dn
  have hd : amp (F.component (s-1)) ≠ amp (F.component (s+1)) := by
    rw [amp,amp,F.field_slope,F.field_slope]
    exact Ne.symm (F.unequal_slopes (le_trans (by decide : 1≤2) (F.away hh ha)) ha)
  have he := balance_limit dm dn hd (hf.identity ha hh hc hn)
  simpa only [ne_eq,zero_mode ha] using he

end Hepta.Mirror.Frame

