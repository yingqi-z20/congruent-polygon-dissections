module
public import Hepta.Turns

@[expose] public section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate


/-- Integer coefficients in ascending order. -/
noncomputable def zval (z : ℂ) : List ℤ → ℂ
  | [] => 0
  | c::l => c + z*zval z l

def weight : List ℤ → ℤ
  | [] => 0
  | c::l => c.natAbs + weight l

def approx (u : ℕ) (n : ℕ) : List ℤ → ℤ
  | [] => 0
  | c::l => c*C (n%42) + approx u (n+u) l

theorem Compass.poly_bound {ρ : ℂ} (h : Compass ρ) (u n : ℕ) (l : List ℤ) :
    |(ρ^n * zval (ρ^u) l).re*H-approx u n l| ≤ (weight l:ℝ) := by
  induction l generalizing n with
  | nil => simp [zval,weight,approx]
  | cons c l ih =>
    have hc : |(c:ℝ)| ≤ c.natAbs := by simp
    have ha := addAbs (mulAbs hc (h.estimate n)) (ih (n+u))
    rw [zval,approx,weight,mul_add,← mul_assoc,← pow_add,add_re]
    push_cast
    rw [show (ρ^n*(c:ℂ)).re = (ρ^n).re*c by simp]
    convert ha using 1
    · congr 1
      ring
    · simp

structure Line where
  d : ℕ
  a : List ℤ
  b : List ℤ
  c : List ℤ

def Line.slot (l : Line) (i : Fin 5) : List ℤ := ![[],[],l.a,l.b,l.c] i
def Line.realizes (l : Line) (L : Layout 7) (z : ℂ) : Prop :=
  ∃ t : ℝ, ∀ i, L.f i 0 = t*zval z (l.slot i)

structure Spec where
  row : Run
  u : ℕ
  line : Line

def Spec.rot (s : Spec) (i : Fin 5) : Step :=
  ⟨(s.row.atIndex i).rev,(s.u*(s.row.atIndex i).angle)%42⟩

noncomputable def Spec.disp (s : Spec) (ρ : ℂ) (i : Fin 5) : ℂ :=
  zval (ρ^s.u) (s.line.slot i)

structure Fits (s : Spec) (L : Layout 7) (ρ : ℂ) (t : ℝ) : Prop where
  h : Compass ρ
  pose : Pose L (ρ^s.u) s.row
  val : ∀ i, L.f i 0 = t * s.disp ρ i

namespace Fits
variable {s : Spec} {L : Layout 7} {ρ : ℂ} {t : ℝ} (f : Fits s L ρ t)
include f

theorem image (i : Fin 5) (x : ℂ) : L.f i x = t*s.disp ρ i + (s.rot i).act ρ x := by
  rw [f.pose.form,f.val,Step.act,Spec.rot,pow_mod_eq f.h.prim.pow_eq_one,pow_mul]

theorem fixed (x : ℂ) : L.f 0 x = x := by
  rw [f.pose.form,f.pose.zero]
  change 0 + (ρ^s.u)^0 * swapConj false x = x
  simp

theorem bounded (i : Fin 5) : ‖L.f i 0‖ ≤ 2 := by
  obtain ⟨x,hx⟩ := L.thick
  have he (j : Fin 5) : ‖L.f j x‖ ≤ 1 := frame_disk (L.sub j ⟨x,interior_subset hx,rfl⟩)
  have hx' := he 0
  rw [f.fixed] at hx'
  have hh := dist_triangle (L.f i 0) (L.f i x) 0
  rw [IsometryEquiv.dist_eq,dist_zero_left,dist_zero_right,dist_zero_right] at hh
  linarith [he i]

theorem anchor {i : Fin 5} (hi : s.line.slot i = []) : L.f i = (s.rot i).motion f.h := by
  ext x : 1
  rw [f.image,Spec.disp,hi,zval,mul_zero,zero_add,Step.motion_apply]

end Fits
end Hepta.Q42

