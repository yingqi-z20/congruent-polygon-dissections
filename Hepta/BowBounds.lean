module
public import Hepta.BowTrim

@[expose] public section
noncomputable section
namespace Hepta.Mirror.Hub.Bar
open Complex Jet
open scoped ComplexConjugate

open Gr
variable {M : Hub} (B : M.Bar) {j k : ℕ}

open scoped Classical
open Bow

open Gap

open Mix Q42
open Filter hiding pi
open Real (pi)

variable {x y : ℝ}


variable {w : Box}

theorem round_small (hw : w.Has B.angles) : (B.d-|B.r|)/2≤argAt w.small := by
  have hp : w.hi.d-w.minR≤2*w.small := by unfold Box.small;omega
  have hq : (w.hi.d:ℝ)-w.minR≤2*(w.small:ℝ) := by exact_mod_cast hp
  rw [argAt,le_div_iff₀ scale_pos]
  change Within _ _ B.d ∧ Within _ _ B.r ∧ Within _ _ B.q at hw
  unfold Box.minR at hq
  linarith only [hq,hw.1.2,least_abs hw.2.1]

theorem small_valid (hw : w.Has B.angles) (hs : B.special=false) (hlt : w.small<fixed 4) :
    (Plane.mk 0 0 (-Dial.sin (fixed 4-w.small)) (4-Dial.sin (fixed 2-w.small))).holds B.pt := by
  have hm : argAt w.small<2/7 := by
    have hh : (w.small:ℝ)<(fixed 4:ℝ) := by exact_mod_cast hlt
    rw [argAt,div_lt_iff₀ scale_pos]
    rw [exact_fixed] at hh
    push_cast at hh
    linarith only [hh]
  have he := (B.usual hs).2.2.2.2.2.1 _ (B.round_small hw) hm
  have z := B.pt.zlow
  have hz := B.pt.zhigh
  have hl := sin_error (fixed 2-w.small)
  have hu := sin_error (fixed 4-w.small)
  rw [show argAt (fixed 2-w.small)=1/7-argAt w.small by
    rw [sub_eq_add_neg,arg_add,loc];unfold argAt;push_cast;ring] at hl
  rw [show argAt (fixed 4-w.small)=2/7-argAt w.small by
    rw [sub_eq_add_neg,arg_add,loc];unfold argAt;push_cast;ring] at hu
  change Real.sin _≤B.pt.z*Real.sin _ at he
  simp only [Plane.holds,Plane.val,Int.cast_zero,zero_mul,zero_add,Int.cast_sub,Int.cast_neg,
    Int.cast_ofNat]
  linarith only [he,(abs_le.mp hl).1,mul_le_mul_of_nonneg_left (abs_le.mp hu).2 z,hz]

theorem bounds (hw : w.Has B.angles) (i : ℕ) : (Bow.bound B.job w i).holds B.pt := by
  have hx := abs_le.mp B.pt.rx
  have hy := abs_le.mp B.pt.iy
  have hz := B.pt.zhigh
  match i with
  | 0 | 1 | 2 | 3 | 4 => norm_num [Bow.bound,Plane.holds,Plane.val]; linarith
  | 5 =>
    cases h : B.special
    · have hv : 13/100<B.pt.z := (B.usual h).2.2.2.2.1
      norm_num [Bow.bound,Plane.holds,Plane.val,job,h]
      linarith only [hv]
    have hv : 1/5<B.pt.z := (B.half h).2.2.2.2.1
    norm_num [Bow.bound,Plane.holds,Plane.val,job,h]
    linarith only [hv]
  | i+6 =>
    rw [Bow.bound] <;> try omega
    split
    next h =>
      simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
      exact B.small_valid hw h.1 h.2
    exact Plane.zero_holds

end Hepta.Mirror.Hub.Bar

