module
public import Hepta.LineData

@[expose] public section
namespace Hepta.Q42
open Complex
open scoped ComplexConjugate


/-- A seed, followed by zero or more signed translations and orthogonal maps. -/
inductive Track where
  | start (j a : ℕ)
  | move (i : Fin 5) (rev : Bool) (p : Track)
  | roll (f : Step) (p : Track)

structure Sample where
  A : ℤ
  B : ℤ
  E : ℤ

def sg (b : Bool) : ℤ := if b then -1 else 1
theorem sg_abs (b : Bool) : |(sg b:ℝ)| = 1 := by cases b <;> norm_num [sg]

namespace Track

def read (s : Spec) : Track → ℕ → Sample
 | .start j a, n => ⟨(16-(a:ℤ))*C ((n+6*j)%42)+a*C ((n+(6*j+6))%42),0,0⟩
 | .move i b p,n =>
    let v := read s p n
    ⟨v.A,v.B+sg b*approx s.u n (s.line.slot i),v.E+weight (s.line.slot i)⟩
 | .roll f p,n => read s p (f.phase n)

noncomputable def pos (ρ : ℂ) : Track → ℂ
  | .start j a => (16-(a:ℂ))*ρ^(6*j)+a*ρ^(6*j+6)
  | .move _ _ p => pos ρ p
  | .roll f p => f.act ρ (pos ρ p)

noncomputable def off (s : Spec) (ρ : ℂ) : Track → ℂ
  | .start _ _ => 0
  | .move i b p => off s ρ p + (sg b:ℂ)*s.disp ρ i
  | .roll f p => f.act ρ (off s ρ p)

noncomputable def val (s : Spec) (ρ : ℂ) (t : ℝ) (p : Track) :=
  ((1/16:ℝ):ℂ)*p.pos ρ + t*p.off s ρ

def advance (s : Spec) (i : Fin 5) (p : Track) : Track := .move i false (.roll (s.rot i) p)
def retreat (s : Spec) (i : Fin 5) (p : Track) : Track := .roll (s.rot i).back (.move i true p)

def lawful : Track → Bool
  | .start _ a => a ≤ 16
  | .move _ _ p => p.lawful
  | .roll _ p => p.lawful

variable {ρ : ℂ} {s : Spec} {t : ℝ} {L : Layout 7}

theorem roll_val (s : Spec) (ρ : ℂ) (t : ℝ) (p : Track) (f : Step) :
    (p.roll f).val s ρ t = f.act ρ (p.val s ρ t) := by rw [val,val,pos,off,f.act_line]

theorem go (f : Fits s L ρ t) (i : Fin 5) (p : Track) :
    (p.advance s i).val s ρ t = L.f i (p.val s ρ t) := by
  rw [advance,f.image,val,pos,off,sg,← roll_val,val]
  norm_num
  ring

theorem undo (f : Fits s L ρ t) (i : Fin 5) (p : Track) :
    (p.retreat s i).val s ρ t = (L.f i).symm (p.val s ρ t) := by
  have he : ∀ x, (s.rot i).back.act ρ (x - t*s.disp ρ i) = (L.f i).symm x := by
    intro x
    obtain ⟨y,rfl⟩ := (L.f i).surjective x
    rw [IsometryEquiv.symm_apply_apply,f.image,add_sub_cancel_left,Step.back_act f.h]
  rw [retreat,roll_val,← he]
  congr 1
  simp [val,pos,off,sg]
  ring

theorem begin_mem (h : Compass ρ) (j a : ℕ) (ha : a ≤ 16) (s : Spec) (t : ℝ) :
    (start j a).val s ρ t ∈ frame 7 1 := by
  have he : (start j a).val s ρ t =
      ((16-(a:ℝ))/16) • ρ^(6*j) + ((a:ℝ)/16) • ρ^(6*(j+1)) := by
    simp [val,pos,off,mul_add,Complex.real_smul]
    ring
  rw [he]
  have hc (i : ℕ) := subset_convexHull ℝ (crown 7 1)
    (show (ρ^(6*i))^7 = 1^7 by rw [h.corner,one_pow])
  exact (convex_convexHull ℝ _) (hc j) (hc (j+1))
    (div_nonneg (sub_nonneg.mpr (by exact_mod_cast ha)) (by norm_num))
    (by positivity) (by ring)

end Track
end Hepta.Q42

