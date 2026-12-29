module
public import Hepta.PetalWorld

@[expose] public section
noncomputable section
namespace Hepta.Petal
open Complex
open scoped ComplexConjugate


/-- c, the real part of p, and its imaginary coordinate relative to
ρ^7 - ρ^35. -/
structure Param where
  c : ℝ
  x : ℝ
  y : ℝ

def Param.bounded (t : Param) := |t.c| ≤ 6 ∧ |t.x| ≤ 4 ∧ |t.y| ≤ 4

def scale : ℤ := 1048576
theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

structure Slab where
  m : ℤ
  r : ℤ

def Slab.has (b : Slab) (x : ℝ) := |x*scale-b.m| ≤ b.r
def Slab.base (n : ℤ) : Slab := ⟨0,n*scale⟩
def Slab.left (b : Slab) : Slab := ⟨b.m - b.r/2,b.r-b.r/2⟩
def Slab.right (b : Slab) : Slab := ⟨b.m + b.r/2,b.r-b.r/2⟩

theorem Slab.initial {x : ℝ} {n : ℤ} (h : |x| ≤ n) : (base n).has x := by
  simp only [has,base,Int.cast_zero,sub_zero,abs_mul,abs_of_pos scale_pos,Int.cast_mul]
  exact mul_le_mul_of_nonneg_right h scale_pos.le

theorem Slab.cover {x : ℝ} {b : Slab} (h : b.has x) : b.left.has x ∨ b.right.has x := by
  have hq : 2*((b.r/2:ℤ):ℝ) ≤ b.r := by exact_mod_cast (show 2*(b.r/2) ≤ b.r by omega)
  simp only [left,right,has,Int.cast_add,Int.cast_sub,abs_le] at h ⊢
  rcases le_total (x*scale) (b.m:ℝ) with hl|hr
  · left; constructor <;> linarith
  · right; constructor <;> linarith

def Slab.low (b : Slab) (k : ℤ) := k*b.m - |k| * b.r

theorem Slab.estimate {x : ℝ} {b : Slab} (h : b.has x) (k : ℤ) :
    (b.low k : ℝ) ≤ k*x*scale := by
  have ht := (abs_le.mp (Q42.mulAbs (le_refl |(k:ℝ)|) h)).1
  simp only [low,Int.cast_sub,Int.cast_mul,Int.cast_abs]
  linarith

structure Box where
  c : Slab
  x : Slab
  y : Slab

def Box.has (w : Box) (t : Param) := w.c.has t.c ∧ w.x.has t.x ∧ w.y.has t.y
def initial : Box := ⟨.base 6,.base 4,.base 4⟩

theorem Box.initial {t : Param} (h : t.bounded) : Petal.initial.has t := by
  exact ⟨Slab.initial (by norm_num; exact h.1),Slab.initial (by norm_num; exact h.2.1),
    Slab.initial (by norm_num; exact h.2.2)⟩

inductive Coord where | c | x | y
def Box.cut (w : Box) (d : Coord) (b : Bool) : Box :=
  let f := if b then Slab.right else Slab.left
  match d with
  | .c => {w with c := f w.c}
  | .x => {w with x := f w.x}
  | .y => {w with y := f w.y}

theorem Box.cover {t : Param} {w : Box} (h : w.has t) (d : Coord) :
    (w.cut d false).has t ∨ (w.cut d true).has t := by
  have ha := Slab.cover h.1
  have hb := Slab.cover h.2.1
  have hc := Slab.cover h.2.2
  cases d <;> simp only [cut,has,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;> tauto

structure Plane where
  a : ℤ
  c : ℤ
  x : ℤ
  y : ℤ
  e : ℤ

def Plane.val (v : Plane) (t : Param) : ℝ := v.a+v.c*t.c+v.x*t.x+v.y*t.y
def Plane.accept (v : Plane) (w : Box) : Bool :=
  decide (0 < (v.a-v.e)*scale + w.c.low v.c + w.x.low v.x + w.y.low v.y)

theorem Plane.strict {t : Param} {w : Box} (h : w.has t) {v : Plane} (g : v.accept w) :
    (v.e:ℝ) < v.val t := by
  have he : (0:ℝ) < ((v.a:ℝ)-v.e)*scale + w.c.low v.c + w.x.low v.x + w.y.low v.y := by
    exact_mod_cast (show 0 < (v.a-v.e)*scale + w.c.low v.c + w.x.low v.x + w.y.low v.y
      from of_decide_eq_true g)
  apply lt_of_mul_lt_mul_right _ scale_pos.le
  unfold val
  linarith only [he,Slab.estimate h.1 v.c, Slab.estimate h.2.1 v.x, Slab.estimate h.2.2 v.y]

end Hepta.Petal
