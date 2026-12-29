module
public import Hepta.UnequalSides

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Frame
open Complex Jet
open scoped ComplexConjugate

open Gr Finset
variable (F : Frame) {j k : ℕ}

open Pencil

variable {s : ℕ} {u w y : ℕ → Duo}

theorem different {a b c : Fin 3}
    (he : (F.v s a:ℂ)+F.v s b+F.v s c=0) : (F.u a:ℂ) ≠ F.u b := by
  intro h
  exact (by decide : ¬3 ∣ 2) (triangle_three he (by
    rw [F.square_phase,F.square_phase,Circle.coe_inj.mp h]))

theorem unequal_slopes (hs : 1 ≤ s) (ha : F.D.agrees s) :
    F.delta (s+1) 0 0 * conj (F.delta (s+1) 0 0) ≠
      F.delta (s-1) 0 0 * conj (F.delta (s-1) 0 0) := by
  have he := F.triangle.mp ha
  have h₀ := F.different he
  have h₁ := F.different (a:=0) (b:=2) (c:=1) (s:=s) (by rw [add_right_comm];exact he)
  have h₂ := F.different (a:=1) (b:=2) (c:=0) (s:=s) (by linear_combination he)
  simp only [F.delta_sum,pow_zero,mul_one,Fin.sum_univ_three,F.signed_next,F.signed_prev hs]
  exact Pencil.unequal he (Pencil.skew he) (Circle.norm_coe _) (Circle.norm_coe _)
    (Circle.norm_coe _) h₀ h₁ h₂

theorem slopes (hh : 6 < F.h) (ha : F.D.agrees s) :
    F.delta (s-1) 0 0 ≠ 0 ∧ F.delta (s+1) 0 0 ≠ 0 := by
  have hl := F.away hh ha
  exact ⟨fun e => F.gap hh (F.delta_zero.mp e) (k:=1) (by decide) (by decide)
    (by rwa [show s-1+1=s by omega]),
    mt F.delta_zero.mp (F.gap hh ha (by decide : 0<1) (by decide))⟩

end Hepta.Mirror.Frame

