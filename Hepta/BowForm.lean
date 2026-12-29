module
public import Hepta.BowInput
public import Hepta.MixBarBuild

@[expose] public section
noncomputable section
namespace Hepta.Bow
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42 Gap Mix


structure Angles where
  d : ℝ
  r : ℝ
  q : ℝ

def Form.eval (p : Form) (u : Angles) : ℝ :=
  p.k/14+(p.a*u.d+p.b*u.r+p.c*u.q)/2

@[simp] theorem Form.eval_const (n : ℤ) (u : Angles) : (const n).eval u=n/14 := by
  simp [const,eval]

@[simp] theorem Form.eval_neg (p : Form) (u : Angles) : (-p).eval u= -p.eval u := by
  change (Form.mk (-p.k) (-p.a) (-p.b) (-p.c)).eval _=_
  simp only [eval,Int.cast_neg]
  ring

@[simp] theorem Form.eval_add (p q : Form) (u : Angles) : (p+q).eval u=p.eval u+q.eval u := by
  change (Form.mk (p.k+q.k) (p.a+q.a) (p.b+q.b) (p.c+q.c)).eval _=_
  simp only [eval,Int.cast_add]
  ring

@[simp] theorem Form.eval_sub (p q : Form) (u : Angles) : (p-q).eval u=p.eval u-q.eval u := by
  change (p+ -q).eval _=_
  rw [eval_add,eval_neg,sub_eq_add_neg]

def Within (l h : ℤ) (t : ℝ) := (l:ℝ)≤t*Dial.scale ∧ t*Dial.scale≤h
def Box.Has (w : Box) (u : Angles) :=
  Within w.lo.d w.hi.d u.d ∧ Within w.lo.r w.hi.r u.r ∧ Within w.lo.q w.hi.q u.q

def argAt (i : ℤ) : ℝ := i/(Dial.scale:ℝ)
theorem scale_pos : 0<(Dial.scale:ℝ) := by norm_num [Dial.scale,Dial.stride]
theorem loc (k : ℤ) : argAt (fixed k)=k/14 := by
  norm_num [argAt,fixed,Dial.scale,Dial.stride]
  ring

theorem arg_add (i j : ℤ) : argAt (i+j)=argAt i+argAt j := by simp [argAt,add_div]

theorem one_error {l h a : ℤ} {t : ℝ} (he : Within l h t) :
    |(a:ℝ)*(2*t*Dial.scale-(l+h))|≤|(a:ℝ)| *((h:ℝ)-l) := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr (by unfold Within at he;constructor <;> linarith))
    (abs_nonneg _)

theorem exact_fixed (k : ℤ) : (fixed k:ℝ)=(k:ℝ)/14*Dial.scale := by
  exact (div_eq_iff scale_pos.ne').mp (loc k)

theorem rounding {z : ℤ} : (↑(z/4):ℝ) ≤ (z:ℝ)/4 ∧ (z:ℝ)/4 ≤ ↑(z/4)+1 := by
  have h : 4*(↑(z/4):ℝ) ≤ z ∧ (z:ℝ) ≤ 4*((↑(z/4):ℝ)+1) := by
    exact_mod_cast (show 4*(z/4)≤z ∧ z≤4*(z/4+1) by omega)
  constructor <;> linarith

theorem Form.enclose {w : Box} {u : Angles} (p : Form) (hw : w.Has u) :
    |p.eval u-argAt (p.center w)| ≤ argAt (p.radius w) := by
  obtain ⟨hd,hr,hq⟩ := hw
  have h₁ := abs_le.mp (one_error (a:=p.a) hd)
  have h₂ := abs_le.mp (one_error (a:=p.b) hr)
  have h₃ := abs_le.mp (one_error (a:=p.c) hq)
  unfold argAt center radius
  have am := rounding (z:=4*fixed p.k + p.a*(w.lo.d+w.hi.d) + p.b*(w.lo.r+w.hi.r) + p.c*(w.lo.q+w.hi.q))
  have ar := rounding (z:=|p.a| *(w.hi.d-w.lo.d) + |p.b| *(w.hi.r-w.lo.r) + |p.c| *(w.hi.q-w.lo.q))
  rw [sub_div' scale_pos.ne',abs_div,abs_of_pos scale_pos,div_le_div_iff_of_pos_right scale_pos,
    abs_le,eval]
  push_cast at am ar ⊢
  rw [exact_fixed] at am
  constructor <;> linarith

end Hepta.Bow

